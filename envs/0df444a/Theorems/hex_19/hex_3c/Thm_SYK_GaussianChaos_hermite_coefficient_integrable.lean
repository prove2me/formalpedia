-- Prove2me | Theorems.hex_19.hex_3c.Thm_SYK_GaussianChaos_hermite_coefficient_integrable
-- name    : SYK.GaussianChaos.hermite_coefficient_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:12.380141+00:00
-- url     : https://prove2.me/theorems/193c4b69-3b55-5d78-ba74-50b8c0e75798
-- title:
--   Gaussian Chaos: hermite coefficient integrable
-- statement:
--   Both expectations in `lem:Gaussian-Hermite-IBP` are genuine integrals
--   under the manuscript's assumptions, including when `α = 0`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L838-L860
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L838-L860

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.hermite_coefficient_integrable (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(∑ i : ι, α i)) f)
    (hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ C : ℝ, 0 < C ∧ ∀ g,
      |partialMulti η f g| ≤
        C * Real.exp (C * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable (fun g => hermiteMulti α g * f g) (gaussianCouplings ι) ∧
      Integrable (partialMulti α f) (gaussianCouplings ι) := by sorry
