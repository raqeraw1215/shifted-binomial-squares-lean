"""Independent exact-arithmetic checks for the shifted-square supplement.

Run with Python 3 and SymPy. The Lean proof uses none of this code.
"""

from collections import Counter
from functools import lru_cache

from sympy import Poly, QQ, Rational, ZZ, bernoulli, binomial, cancel, expand, symbols


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


n, b, a, r, c, x, y, z, t = symbols("n b a r c x y z t")


@lru_cache(None)
def moment(k):
    """Mean of the 2k-th power on the centered grid of width r."""
    return cancel(2 * bernoulli(2*k+1, (r+2)/2) / ((2*k+1)*(r+1)))


@lru_cache(None)
def mixed(i, j):
    """Mean of (r^2/4 - z^2)^i z^(2j) on the same grid."""
    return expand(sum((-1)**k * binomial(i, k) * (r**2/4)**(i-k) * moment(j+k)
                      for k in range(i+1)))


h = (a+b)/2
A = 2*(8*h*n**2+8*h*n+h+8*n**3+10*n**2+2*n)
B = -2*(8*h**3*n+2*h**3+10*h**2*n**2+4*h**2*n-h*n**2-2*n**4-2*n**3)
C = 2*h**3*(h+n)**2


def mean(i):
    return sum(v*mixed(i, j) for j, v in enumerate((C, B, A)))


D0 = (n+a-1)*(b+1)
I = a*(n+b)*(n+b+1)*(n+b+2)
O = D0*(n+a)*(n+a+1)
K = a*(b+1)*(a+b+3*n+1)-n**3+n
check(expand(I-O-(b-a+1)*K) == 0, "edge factor")
P = (30*D0**2*(mean(0)-4*(n+1)*(n+h)*a**2*(n+b)**2)
     + 30*(a+b)*n**2*K*(I+O))


def penultimate():
    m, s = b+c, 2*b+c
    p = m**2*(s+1)**2*((b*s-2)**2+c**2)-((b+1)*(m+1)*(s-1)*(s-2))**2
    H = Poly(p, b).homogenize(t).as_expr()
    T = (x+1)**2+x/2
    positive = Poly(p.subs({c: x+2, b: (x+2)**2+(x+2)/2+y}), x, y)
    one = Poly(p.subs({c: 1, b: 2+y}), y)
    negative = Poly(-H.subs({b: z+T*y, c: x+1, t: y+z})-16*(y+z)**6, x, y, z)
    check(min(positive.coeffs()) > 0 and positive.TC() == 12008, "positive side")
    check(min(one.coeffs()) > 0 and one.TC() == 324, "unit offset")
    check(min(negative.coeffs()) >= 0 and p.subs({b: 1, c: 1}) == -16, "negative side")
    print("Penultimate coefficient verified on both sides of the threshold.")


def sufficient():
    expr = 112*((n+2)*P+30*D0**2*mean(1))
    target = Poly(expr.subs({n: a+r+c, b: a+r}, simultaneous=True), a, r, c, domain=ZZ)
    work = Counter(target.as_dict())
    factors = (a+r-128*c**2, (r-30*c)**2, a+r-128*c, a+r-128)
    groups = [Counter() for _ in factors]
    forms = [Poly(f, a, r, c).as_dict() for f in factors]

    def subtract(group, m, amount):
        check(min(m) >= 0 and amount >= 0, "invalid multiplier")
        groups[group][m] += amount
        for powers, coeff in forms[group].items():
            work[tuple(i+j for i, j in zip(m, powers))] -= coeff*amount

    def ceiling(m, divisor=128):
        return -(work[m] // divisor)

    def remove_squares(power):
        for m in list(work):
            i, j, k = m
            if k == power and work[m] < 0:
                subtract(0, (i, j, k-2), ceiling(m))

    for k in range(13, 1, -1):
        remove_squares(k)
    for m in list(work):
        i, j, k = m
        if k == 1 and work[m] < 0:
            if sum(m) == 11:
                subtract(1, (i, j-1, 0), ceiling(m, 60))
            else:
                subtract(2, (i, j, 0), ceiling(m))
    remove_squares(2)
    for degree in range(1, 12):
        for m in list(work):
            if sum(m) == degree and work[m] < 0:
                if degree <= 9 or (degree == 10 and m[1] >= 4) or m[1] >= 9:
                    subtract(3, m, ceiling(m))
    for j, k in enumerate((538, 2605, 5577, 6959, 6339), 4):
        subtract(3, (11-j, j, 0), k)

    sextics = 0
    for j, u in enumerate((7, Rational(15, 2), 8, 8, 8, 8, 3)):
        L = work.pop((7-j, j+6, 0))
        M = work.pop((8-j, j+4, 0))
        N = -work.pop((9-j, j+2, 0))
        H = work.pop((10-j, j, 0))
        check(L > 0 and M > 0 and (N-3*u**2*L)**2 <= 4*M*(H-2*u**3*L),
              "sextic discriminant")
        sextics += a**(7-j)*r**j*(L*r**6+M*a*r**4-N*a**2*r**2+H*a**3)

    def positive_poly(coeffs):
        check(min(coeffs.values()) >= 0, "negative multiplier coefficient")
        return sum(v*a**i*r**j*c**k for (i, j, k), v in coeffs.items())

    result = sextics + positive_poly(work)
    result += sum(f*positive_poly(p) for f, p in zip(factors, groups))
    check(target == Poly(result, a, r, c, domain=ZZ), "full sufficient identity")
    counts = [sum(bool(v) for v in p.values()) for p in groups+[work]]
    check(counts == [135, 9, 19, 31, 351], "coefficient counts")
    print("Upper bound 128 verified with seven sextics. Multiplier and remainder sizes", counts)


def obstruction():
    cutoff = 29*c**2
    row = cutoff+c
    width = 13*c
    start = cutoff-width
    scale = cutoff-24*c
    edge = (start+1)*(row+start)
    diff = edge**2-scale*(row-1)*(2*edge+width*(row-1))
    check(min(Poly(diff.subs(c, x+150), x).coeffs()) > 0, "upper ratio")
    check(min(Poly((6*scale-width**2).subs(c, x+150), x).coeffs()) > 0, "radius")
    sub = {a: start, b: cutoff, n: row, r: width}
    U = P.subs(sub) * scale**5
    for i, coefficient in enumerate((1, 2, 6, 24, 84), 1):
        U += (30*D0**2*mean(i)).subs(sub) * scale**(5-i) / coefficient
    poly = Poly(-expand(U).subs(c, x+150), x, domain=QQ)
    check(poly.degree() == 28 and len(poly.terms()) == 29 and min(poly.coeffs()) > 0,
          "interior obstruction")
    print("Lower bound 29 verified. All 29 coefficients of the negated certificate are positive.")


def outward():
    p = P.subs(r, b-a)
    for indices in ({a: x+1, n: x+y+1, b: x+2*y+2}, {a: 0, n: x+2, b: 2*x+5}):
        q = Poly(p.subs(indices, simultaneous=True), x, y)
        check(min(q.coeffs()) > 0 and q.TC() > 0, "extra degree")
    print("Outward extension through degree 2n+1 verified.")


if __name__ == "__main__":
    penultimate()
    sufficient()
    obstruction()
    outward()
