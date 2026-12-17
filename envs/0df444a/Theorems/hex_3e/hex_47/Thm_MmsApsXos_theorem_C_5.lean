-- Prove2me | Theorems.hex_3e.hex_47.Thm_MmsApsXos_theorem_C_5
-- name    : MmsApsXos.theorem_C_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:05.997026+00:00
-- url     : https://prove2.me/theorems/3e474104-b701-5851-9e48-51c68b8d83a4
-- title:
--   γ_n^n(1−δ,ε) − ε ≥ α + (ρ−α)/2 for large n, α ∈ [3/11, ρ) (corrected: ρ < 1/3)
-- statement:
--   Let $\rho<1/3$ satisfy $2(12\rho-3)\ln(3\rho)=(1-3\rho)(3\ln3-4)$ and $\alpha\in[3/11,\rho)$. For any $\varepsilon,\delta\to0$ as $n\to\infty$ there is $n_\alpha$ such that for all $n\ge n_\alpha$, $\gamma^n_n(1-\delta,\varepsilon)-\varepsilon\ge\alpha+(\rho-\alpha)/2$ (process of Definition C.3).
--
--   Differences from the source:
--   - correction: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation's second root ρ = 1/3 makes the claim false: for α = 0.3, δ (or x) = 0.01 the process falls below α after about 0.86n steps (n = 10^4, 10^5); the intended root is ρ ≈ 0.2767738 (p. 4, Theorem B.1)
--   - reading: for any ε, δ → 0 as n → ∞ → for all sequences ε(n) > 0 and δ(n) ≥ 0 tending to 0 (the threshold may depend on them); reason: standard reading of the asymptotic quantifier; δ ≥ 0 is the domain β = 1 − δ ≤ 1 of Definitions C.2/C.3
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.5, p. 51

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem C.5** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem C.5,
p. 51), corrected. Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)` with `ρ < 1/3`, and
`α ∈ [3/11, ρ)`. For any `ε, δ → 0` there is `n_α` such that for all `n ≥ n_α`,
`γ^n_n(1 − δ, ε) − ε ≥ α + (ρ − α)/2`.

**Formalization Note.** `ε(n) > 0`, `δ(n) ≥ 0` are sequences tending to `0`. The process is
Definition C.3, `gammaF α n (1 − δ n) (ε n) n`. `ρ < 1/3` excludes the degenerate root `1/3`
(for which the claim fails at `α = 0.3`); the intended root is `ρ ≈ 0.2767738` (p. 4). -/
theorem theorem_C_5 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ)
    (ε δ : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hδ : ∀ n, 0 ≤ δ n)
    (hε0 : Filter.Tendsto ε Filter.atTop (nhds 0)) (hδ0 : Filter.Tendsto δ Filter.atTop (nhds 0)) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → α + (ρ - α) / 2 ≤ gammaF α n (1 - δ n) (ε n) n - ε n := by sorry

end MmsApsXos
