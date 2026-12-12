"""Reproduce the two finite polynomial certificates over QQ with SymPy."""
from sympy import Poly, QQ, cancel, expand, symbols


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def boundary_mean(n, b, a):
    """Return U/(r+1) from the centered grid, before clearing denominators."""
    h = (a + b) / 2
    r = b - a
    scale = 2 * (n + 1) * (n + h) / h
    z = symbols("z")
    i, j = h + z, h - z
    X, Y = n + i, n + j
    T = n**2 * (X**2 * (X + 1)**2 + Y**2 * (Y + 1)**2) - 2 * (n + 1)**2 * X**2 * Y**2
    G = X**2 * j**2 * (2 * z + 1) - i**2 * Y**2 * (2 * z - 1)
    quartic = Poly(expand(h * T + 2 * (n + 1) * (n + h) * G), z)
    require(quartic.degree() == 4 and quartic.nth(1) == quartic.nth(3) == 0, "parity")
    mean = (quartic.nth(4) * r * (r + 2) * (3 * r**2 + 6 * r - 4) / 240
            + quartic.nth(2) * r * (r + 2) / 12 + quartic.nth(0))
    incoming = a * (n + b) * (n + b + 1) * (n + b + 2) / ((n + a - 1) * (b + 1))
    E = n**2 * (incoming**2 - (n + a + 1)**2 * (n + a)**2)
    return mean + 2 * h * (E / (r + 1) - scale * a**2 * (n + b)**2)


def shifted():
    a, x, y = symbols("a x y")
    n = a + x + y + 1
    b = a + x + 2 * y + 2
    denominator = (n + a - 1) * (b + 1)
    expr = cancel(30 * denominator**2 * boundary_mean(n, b, a))
    polynomial = Poly(expr, a, x, y, domain=QQ)
    require(polynomial.total_degree() == 11, "degree bound")
    require(len([v for v in polynomial.coeffs() if v < 0]) == 8, "negative count")
    rows = [
        (a**7, 48, 800, 3840),
        (a**6 * x, 276, 4584, 26400),
        (a**6 * y, 2592, 1824, 37440),
        (a**5 * x**2, 672, 10492, 70032),
        (a**5 * x * y, 7236, 12232, 230448),
        (a**4 * x**3, 897, 11674, 91316),
        (a**4 * x**2 * y, 10878, 10216, 552944),
        (a**3 * x**4, 708, 5269, 61228),
    ]
    for m, L, N, H in rows:
        require(L > 0 and 4 * L * H > N**2, "quadratic discriminant")
        expr -= m * (L * x**4 - N * a * x**2 + H * a**2)
    residual = Poly(expr, a, x, y, domain=QQ)
    require(len(residual.terms()) == 323 and min(residual.coeffs()) > 0, "shifted remainder")
    print("Positive offsets: 8 positive quadratic forms, 323 positive remainder coefficients.")


def diagonal():
    a, r, w = symbols("a r w")
    n = a + r
    V = (6 * r**2 * (a + r) * (2 * a + r) * (4 * a + 3 * r)
         - 400 * a**4 - 1084 * a**3 * r - 996 * a**2 * r**2 - 319 * a * r**3 - 9 * r**4)
    expr = cancel(360 * (4 * a + 3 * r) * (2 * a + r - 1)**2 * boundary_mean(n, n, a) - V**2)
    residual = Poly(expr.subs(a, w + 1), w, r, domain=QQ)
    require(len(residual.terms()) == 45 and min(residual.coeffs()) == 1251, "diagonal remainder")
    require(residual.nth(0, 0) == 70400, "constant term")
    print("Zero offset: 45 positive remainder coefficients, constant term 70400.")


if __name__ == "__main__":
    shifted()
    diagonal()
