# Exponential Improvement Over Lu & Zhao (2009) on Turán's Clique Problem $\pi(K_{r+1}^{(r)})$ for Even $r \equiv 2 \pmod{6}$

[![CI](https://github.com/lluiseriksson/turan-even-mod3/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/turan-even-mod3/actions/workflows/ci.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

## Main Result (Mod-3 Handshaking Theorem at $N = r + 3$)

For **every integer $r \ge 8$ with $r \equiv 2 \pmod{3}$**—and in particular for **every even uniformity $r \equiv 2 \pmod{6}$ ($r = 8, 14, 20, 26, 32, \dots$)**—and every $N \ge r + 3$:

$$\frac{\mathrm{ex}(N, K_{r+1}^{(r)})}{\binom{N}{r}} \;\le\; B(r)\!\left(1 + \frac{\alpha(r)}{N - r - 2} + \frac{1 - \alpha(r)}{N - r - 1}\right) \;\le\; \frac{N - r - 1}{N - r - 2}\,B(r),$$

where

$$B(r) := 1 - \frac{1}{r} - \frac{2(r - 5)}{r(r + 3)(r^2 + 4r + 6)} = \frac{(r + 1)(r^3 + 5r^2 + 6r - 8)}{r(r + 3)(r^2 + 4r + 6)}, \qquad \alpha(r) := \frac{2r(r+1)}{(r+3)(r^2+4r+6)}.$$

In particular, for every even $r \equiv 2 \pmod{6}$ ($r \ge 8$), the complementary Turán density satisfies
$$t(r + 1, r) := 1 - \pi(K_{r+1}^{(r)}) \;\ge\; \frac{1}{r} + \frac{2(r - 5)}{r(r + 3)(r^2 + 4r + 6)} = \frac{1}{r} + \frac{2}{r^3} - O(r^{-4}).$$

This improves the 17-year-old upper bound of **Lu & Zhao (2009)** (*SIAM J. Discrete Math.* 23(3), 1324–1334)—whose deficit below $1 - 1/r$ decays as $\Theta\bigl(\frac{(p-1)!}{2}\,r^{-2p+3}\bigr)$ for fixed $p = \mathrm{spf}(r - 1) \ge 5$ (giving at least an $\Omega(r^4)$ gain everywhere, and a super-exponential improvement whenever $p = r - 1$ is prime)—and even quadruples Lu & Zhao's best-case even-$r$ leading constant ($2/r^3$ vs. $1/(2r^3)$ for $r \equiv 4 \pmod 6$).

### Landmark Bounds for Even Uniformities $r \equiv 2 \pmod{6}$

| Clique | $p = \mathrm{spf}(r{-}1)$ | $B(r)$ (exact) | $B(r)$ (dec.) | Our Deficit $\delta(r)$ | Lu–Zhao (2009) $\delta_{\mathrm{LZ}}(r)$ | Gain Ratio | Crossover $N_0$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $K_9^{(8)}$ | 7 | `327 / 374` | `0.87433155` | `1 / 1496` (`6.68e-4`) | `2.32e-9` | **$2.88 \times 10^{5}\times$** | `1,319` |
| $K_{15}^{(14)}$ | 13 | `4750 / 5117` | `0.92827829` | `3 / 10234` (`2.93e-4`) | `6.12e-21` | **$4.79 \times 10^{16}\times$** | `3,183` |
| $K_{21}^{(20)}$ | 19 | `8848 / 9315` | `0.94986581` | `1 / 7452` (`1.34e-4`) | `5.52e-34` | **$2.43 \times 10^{29}\times$** | `7,101` |
| $K_{27}^{(26)}$ | 5 | `47484 / 49387` | `0.96146759` | `7 / 98774` (`7.09e-5`) | `8.27e-10` | **$8.57 \times 10^{4}\times$** | `13,595` |
| $K_{33}^{(32)}$ | 31 | `52349 / 54040` | `0.96870836` | `9 / 216160` (`4.16e-5`) | `1.22e-62` | **$3.41 \times 10^{57}\times$** | `23,301` |

*(For odd $r \equiv 5 \pmod 6$, Chung–Lu 1999 already yields the sharper $\Omega(1/r^2)$ deficit; our theorem's new records apply to the entire infinite even-uniformity family $r \equiv 2 \pmod 6$.)*

## Verification & Reproducibility

1. **Zero-Float Pure-Integer Verifier (`verify/verify_zero_float.py`)** — AST self-audited (zero floats, zero `/`, strict stdlib whitelist); verifies all algebraic, local Case-1/Case-2, diagonal, and mod-3 identities across 99 uniformities ($8 \le r \le 302$) plus exact integer Lu–Zhao improvement ratios.
2. **Independent Exact-Fraction Cross-Auditor (`verify/verify_cross_and_invariance.py`)** — AST self-audited (zero floats); independently verifies all 7 global-to-local averaging identities and the complete global SOS decomposition (`LHS == RHS`) on concrete $N$-vertex $r$-graphs, all 3 extremal profiles, and exact coding-theory milestones.
3. **Zero-Dependency Lean 4.31.0 Formalization (`lean/TuranEvenMod3/`)** — Builds with `0 sorry`, `0 admit`, `0 native_decide`, zero warnings, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Formally proves the universal polynomial identities, `S2d` cancellation, the mod-3 arithmetic obstruction and Case-1/Case-2 master inequalities on any finite codegree vector `c : Fin (npair r) → Int` with `0 ≤ c p ≤ r` and `3 ∣ ∑ c p`, both diagonal convexity bounds (`diag_Qb_bound`, `diagSmallGapScaled_nonneg`), the algebraic global finite-$N$ two-term and single-term envelopes (`global_finite_n_two_term`, `two_term_implies_single_term`), finite-$N$ crossovers below de Caen's $1 - 1/r$, and all 5 Table 1 landmark instantiations. (The combinatorial complement $3$-graph bijection, $3$-uniform Handshaking divisibility, and concrete finite-$N$ double-counting bridge are proved in Section 2 of `paper/paper.tex` and directly verified on finite hypergraphs by `verify/verify_cross_and_invariance.py`.)

```bash
python verify/verify_zero_float.py
python verify/verify_cross_and_invariance.py
cd lean && lake build
```
