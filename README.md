# A sharp threshold for coefficientwise log-convexity of shifted rising-binomial squares

**Ryan Shi, Daniel Chen, and Zhengyang Yu** · Preprint draft

For integers $n,c\ge 0$, define

$$
P_{n,c}(q)=\sum_{k=0}^{n+c}\binom{n+k}{k}^{2}q^k.
$$

For $n\ge 1$, set $D_{n,c}=P_{n-1,c}P_{n+1,c}-P_{n,c}^2$. Then

$$
D_{n,c}\in\mathbb Z_{\ge0}[q]
\quad\Longleftrightarrow\quad
[q^{2(n+c)}]D_{n,c}\ge0
\quad\Longleftrightarrow\quad
c^2\le n+\lceil c/2\rceil.
$$

All coefficients through degree $2n+1$ (including the supplement) are nonnegative even when the top coefficient is negative. Only $c=0$ and $c=1$ work for every $n\ge1$.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean source](ShiftedSquares.lean) · [Verification log](verification.txt)

## Supplement on inward truncations

[English proof (PDF)](paper/inward.pdf) · [中文完整证明](Inward-ZH.md) · [LaTeX](paper/inward.tex) · [Polynomial checks](check_inward.py)

Write $F_{n,b}=\sum_{i=0}^b\binom{n+i}{i}^2q^i$ and $C_d=[q^d]\bigl(F_{n-1,b-1}F_{n+1,b+1}-F_{n,b}^2\bigr)$. In this supplement the offset is measured **inward**, so $n=b+c$ with $b,c\ge1$. Let $T(c)$ be the least positive integer such that all coefficients are nonnegative for every $b\ge T(c)$.

- The penultimate coefficient $C_{2b-1}$ is strictly positive exactly when $b\ge c^2+\lceil c/2\rceil$. Below this threshold it is strictly negative.
- For every $c\ge1$, we have $c^2+\lceil c/2\rceil\le T(c)\le128c^2$. For $c\ge150$, the stronger bound $29c^2<T(c)\le128c^2$ holds. The exact cutoff remains open.
- For every $c\ge150$, take $b=29c^2$. Every coefficient below degree $b$ and the highest $4c+1$ coefficients are nonnegative, yet $C_{2b-13c}<0$. Testing nonnegativity in any fixed number of positions at both ends can therefore miss a negative coefficient.

The supplement also extends the unconditional outward range to $d\le2n+1$. The original manuscript remains unchanged. The separate supplement describes its use of AI.

## Reproduction

The project pins Lean 4.24.0 and Mathlib v4.24.0. The single Lean file imports only Mathlib modules. With Lean and Lake available, run the following in the project root.

```sh
lake exe cache get
lake env lean -DwarningAsError=true ShiftedSquares.lean
```

The file prints the definitions and audits the following theorems in the namespace `SunSquare.Shift`.

- `through_twice_row` proves nonnegativity for all degrees up to twice the row.
- `all_iff_top` proves equivalence with the sign at the top degree.
- `sharp_threshold` gives the criterion for arbitrary nonnegative offsets.
- `all_centers_iff` classifies offsets that work for every positive center.

For the supplement, see `Penultimate.inward_sign`, `inward_eventual`, `inward_obstruction`, `onset_quadratic`, `no_fixed_window` and `through_twice_row_add_one` in the same file. Run `python check_inward.py` to check the additional polynomial identities and `tectonic paper/inward.tex` to typeset the supplement.

The recorded checks use only `propext`, `Classical.choice` and `Quot.sound`. The Lean proof uses integer polynomials and rational inequalities. The Python script is an independent check of the finite polynomial expansions. Run `python check_certificate.py` with SymPy 1.14.0 installed. The LaTeX file has an inline bibliography and compiles with `tectonic paper/main.tex`.

## Prior work

The transition for the leading coefficient comes from a vertical ray of Pascal's triangle. The theorem here extends that transition to the entire coefficient vector. [Su and Wang, Proposition 2](https://arxiv.org/pdf/0809.1579#page=8)

The zero offset is the square case of the second family in Sun's Conjecture 1.1(i). The cited public proofs cover this case and use related summation and boundary techniques. [Sun](https://arxiv.org/html/2505.02767v4) · [November 22 archive](https://doi.org/10.5281/zenodo.24438493) · [December 1 proof](https://github.com/FlareZ123/sniper/blob/fc8a2e2fea6da42e9cae130deee86bcefad2a650/problems/sun-binomial-q-log-convexity/im-results/r2-complete-agent22.md) · [He](https://doi.org/10.5281/zenodo.24807847)

## Research process and use of AI

The project began with a request to study the square case of Sun's conjecture and verify the proof in Lean. A follow-up request asked for a generalization. OpenAI Codex agents proposed the shifted family, developed the proof and its algebraic certificates, wrote and ran the Lean formalization, searched for related work, and drafted the manuscript.
