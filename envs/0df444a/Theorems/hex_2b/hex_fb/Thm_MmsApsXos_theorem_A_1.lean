-- Prove2me | Theorems.hex_2b.hex_fb.Thm_MmsApsXos_theorem_A_1
-- name    : MmsApsXos.theorem_A_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:12.893832+00:00
-- url     : https://prove2.me/theorems/2bfbe562-7928-54e7-a7ef-dc58efdc98d8
-- title:
--   Sufficient condition (1) for γ_n^n ≥ ρ, and the limit α ≤ 3/11
-- statement:
--   (1) Let $0<\alpha\le3/11$, $\alpha\le\rho<1$, and integers $1\le k\le n$. If $\frac{2(1-\rho+\alpha\ln\rho)}{1-\alpha}\ge1+\frac{k-\rho k}{n}+\frac{2(k-\rho k)}{\rho k(\rho k+1)}+\frac2k$, then the process of Definition A.1 satisfies $\gamma^n_n\ge\rho$. (2) For $\alpha\in[1/4,3/11)$ and $\rho$ with $2(1-\rho+\alpha\ln\rho)=1-\alpha$, for every $0<\delta<\rho-\alpha$ there is $n_\delta$ with $\gamma^n_n\ge\alpha+\delta$ for all $n\ge n_\delta$.
--
--   Differences from the source:
--   - reading: α ≤ ρ < 1 (α unrestricted in the statement) → 0 < α ≤ 3/11; reason: Section A.3 ('Algorithm performance when α ≤ 3/11') and α is an approximation ratio in (0, 1] (p. 3)
--   - encoding: integer k ≤ n → 1 ≤ k ≤ n; reason: condition (1) divides by k
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.1, p. 30

import Mathlib
import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes

namespace MmsApsXos

/-- **Theorem A.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.1,
p. 30). Let `α ≤ ρ < 1`, consider the process `γ^i_n` of Definition A.1 and an integer `k ≤ n`.
If
`2(1 − ρ + α ln ρ)/(1 − α) ≥ 1 + (k − ρk)/n + 2(k − ρk)/(ρk(ρk + 1)) + 2/k` (1),
then `γ^n_n ≥ ρ`. As a corollary, for any `α ∈ [1/4, 3/11)` and `ρ` with
`2(1 − ρ + α ln ρ) = 1 − α`, for every constant `0 < δ < ρ − α` there is `n_δ` with
`γ^n_n ≥ α + δ` for all `n ≥ n_δ`.

**Formalization Note.** Section A.3 treats `α ≤ 3/11`, and `α > 0` is an approximation ratio;
`k ≥ 1` because (1) divides by `k`. `γ^n_n` is `gammaA1 α n n` (paper indexing). Both parts are
stated, the second for every root `ρ` of the equation (a root below `α` leaves no `δ`). -/
theorem theorem_A_1 :
    (∀ (α ρ : ℝ), 0 < α → α ≤ 3 / 11 → α ≤ ρ → ρ < 1 → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      1 + ((k : ℝ) - ρ * k) / n + 2 * ((k : ℝ) - ρ * k) / (ρ * k * (ρ * k + 1)) + 2 / (k : ℝ) ≤
        2 * (1 - ρ + α * Real.log ρ) / (1 - α) →
      ρ ≤ gammaA1 α n n) ∧
    (∀ (α ρ : ℝ), 1 / 4 ≤ α → α < 3 / 11 → 2 * (1 - ρ + α * Real.log ρ) = 1 - α →
      ∀ δ : ℝ, 0 < δ → δ < ρ - α → ∃ nδ : ℕ, ∀ n : ℕ, nδ ≤ n → α + δ ≤ gammaA1 α n n) := by sorry

end MmsApsXos
