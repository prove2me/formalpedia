-- Prove2me | Theorems.hex_25.hex_9e.Thm_DiasRalphCVRepeater_breakeven_example
-- name    : DiasRalphCVRepeater.breakeven_example
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:58.413686+00:00
-- url     : https://prove2.me/theorems/259e4e31-de43-5977-a783-d9fa31bbea8d
-- title:
--   Break-even example $\eta=0.04$, $\chi=0.9$, $N=3$: break-even at $M=8$
-- statement:
--   Let $\eta=0.04$, $\chi=0.9$, $N=3$ and $Q_M=(2M)^{\frac N2\log_2(\chi^4\eta)}$, the middle expression of (6). For the repeater's link counts $M=2^k$:
--
--   - $Q_M\le\eta^{M-1/2}$ for $M=1,2,4$;
--   - $Q_M>\eta^{M-1/2}$ for every $k\ge3$, so $M=8$ is the break-even point;
--   - $2.5\times10^{-10}\le Q_8<3.5\times10^{-10}$ and $2.5\times10^{-11}\le\eta^{8-1/2}<3.5\times10^{-11}$, i.e. $Q_8\approx3\times10^{-10}$ and $\eta^{M-1/2}\approx3\times10^{-11}$ to one significant figure.
--
--   Differences from the source:
--   - reading: 'P_M ≈ 3 × 10⁻¹⁰' for these parameters → Q_M = (2M)^{(N/2)log₂(χ⁴η)}, the middle expression of (6); reason: the page evaluates (6), whose P_M is the approximation via (5); the exact P of one iteration is not computed there
--   - reading: 'the break-even point is around M = 8' → Q_M ≤ η^{M−1/2} for M = 1, 2, 4 and Q_M > η^{M−1/2} for all M = 2^k, k ≥ 3; reason: the repeater's link counts are powers of two; M = 8 is the first at which (6) holds, and it holds from there on
--   - reading: '≈ 3 × 10⁻¹⁰ >> η^{M−1/2} ≈ 3 × 10⁻¹¹' → half-open intervals [2.5, 3.5) × 10⁻¹⁰ and [2.5, 3.5) × 10⁻¹¹ for Q₈ and η^{7.5}; reason: one-significant-figure roundings (exact 3.27 × 10⁻¹⁰ and 3.28 × 10⁻¹¹); '>>' is informal and the intervals give a ratio above 7
-- source:
--   Dias, Ralph, Quantum Repeaters Using Continuous Variable Teleportation, arXiv:1611.02794v1, Break-even example eta = 0.04, chi = 0.9, N = 3 (p. 3, unlabelled), p. 3

import Mathlib

namespace DiasRalphCVRepeater

/-- arXiv:1611.02794v1, p. 3: with `η = 0.04`, `χ = 0.9`, `N = 3` and
`Q_M = (2M)^{(N/2) log₂(χ⁴η)}` (the middle expression of (6)), the repeater's link counts
`M = 2^k` satisfy `Q_M ≤ η^{M−1/2}` for `M = 1, 2, 4` and `Q_M > η^{M−1/2}` for every `k ≥ 3`
(break-even at `M = 8`), and `Q₈ ≈ 3 × 10⁻¹⁰`, `η^{8−1/2} ≈ 3 × 10⁻¹¹` to one significant figure. -/
theorem breakeven_example :
    (∀ k : ℕ, k ≤ 2 →
      (2 * (2 : ℝ) ^ k) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) ≤
        (0.04 : ℝ) ^ ((2 : ℝ) ^ k - 1 / 2)) ∧
    (∀ k : ℕ, 3 ≤ k →
      (2 * (2 : ℝ) ^ k) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) >
        (0.04 : ℝ) ^ ((2 : ℝ) ^ k - 1 / 2)) ∧
    ((2.5e-10 : ℝ) ≤ (2 * 8 : ℝ) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) ∧
      (2 * 8 : ℝ) ^ ((3 / 2 : ℝ) * Real.logb 2 ((0.9 : ℝ) ^ 4 * 0.04)) < 3.5e-10) ∧
    ((2.5e-11 : ℝ) ≤ (0.04 : ℝ) ^ ((8 : ℝ) - 1 / 2) ∧
      (0.04 : ℝ) ^ ((8 : ℝ) - 1 / 2) < 3.5e-11) := by sorry

end DiasRalphCVRepeater
