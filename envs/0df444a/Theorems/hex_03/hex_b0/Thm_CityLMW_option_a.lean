-- Prove2me | Theorems.hex_03.hex_b0.Thm_CityLMW_option_a
-- name    : CityLMW.option_a
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-04T22:30:38.329748+00:00
-- url     : https://prove2.me/theorems/03b0b51e-5964-5650-8f3e-3ce786d52ab3
-- title:
--   Theorem 4.4 Option A — parameter arithmetic
-- statement:
--   Fix $\varepsilon>0$ and $c\ge1$. For all sufficiently large $N$ there are a prime $d$ with $\log^{2/\varepsilon}N<d\le2\log^{2/\varepsilon}N+2$ and $m\le\frac{\varepsilon}{2}\log N/\log\log N+1$ (base-2 logarithms) with $N\le d^m$ and $$d^m\,(m\,c\log N)^m\le d\cdot m\,c\log N\cdot N^{1+\varepsilon}.$$ With $O(\log m+\log d+\log\lambda)\le c\log N$ for $\lambda\le N$ this bounds the dominant factor $d^m m^m O(\log m+\log d+\log\lambda)^m$ of the preprocessing time by $N^{1+\varepsilon}\mathrm{poly}(\log N)$; the $\mathrm{poly}(m,d,\lambda)$ factor of Theorem 2.1 is not included.
-- source:
--   W.-K. Lin, E. Mook, D. Wichs, Doubly Efficient Private Information Retrieval and Fully Homomorphic RAM Computation from Ring LWE, STOC 2023, https://eprint.iacr.org/2022/1703, Option A in the Efficiency paragraph, p. 23

import Definitions.hex_60.hex_c0.Def_CityLMW

namespace CityLMW

/-- **Theorem 4.4, parameter choice (Option A).** Fix `ε > 0` and `c ≥ 1`. For all large `N`
there are a prime `d` with `log^{2/ε} N < d ≤ 2·log^{2/ε} N + 2` and `m` with `N ≤ d^m` and
`m ≤ (ε/2)·log N / log log N + 1` (logarithms base 2) such that
`d^m · m^m · (c·log N)^m ≤ d · m·c·log N · N^{1+ε}`.
Bounding `O(log m + log d + log λ)` by `c·log N` (for `λ ≤ N`, as in footnote 16), this is the
bound `O(N^{1+ε})·poly(λ, log N)` on `d^m · m^m · O(log m + log d + log λ)^m`, the
preprocessing time of Theorem 2.1, while `d` and `m` are polylogarithmic in `N`. (The
`poly(m, d, λ)` factor of Theorem 2.1 is not included.) -/
theorem option_a (ε c : ℝ) (hε : 0 < ε) (hc : 1 ≤ c) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ d m : ℕ, d.Prime ∧ N ≤ d ^ m ∧
      Real.logb 2 N ^ (2 / ε) < d ∧ (d : ℝ) ≤ 2 * Real.logb 2 N ^ (2 / ε) + 2 ∧
      (m : ℝ) ≤ ε / 2 * Real.logb 2 N / Real.logb 2 (Real.logb 2 N) + 1 ∧
      (d : ℝ) ^ m * (m * c * Real.logb 2 N) ^ m ≤
        d * (m * c * Real.logb 2 N) * (N : ℝ) ^ (1 + ε) := by sorry

end CityLMW
