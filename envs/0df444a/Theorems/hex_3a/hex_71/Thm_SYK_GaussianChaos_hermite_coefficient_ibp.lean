-- Prove2me | Theorems.hex_3a.hex_71.Thm_SYK_GaussianChaos_hermite_coefficient_ibp
-- name    : SYK.GaussianChaos.hermite_coefficient_ibp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:58:18.731216+00:00
-- url     : https://prove2.me/theorems/3a712875-a6ce-58e6-a697-d172d8e582da
-- title:
--   Gaussian Chaos: hermite coefficient ibp
-- statement:
--   `lem:Gaussian-Hermite-IBP`: only the partial derivatives indexed by
--   `η ≤ α` need exponential growth, and finite smoothness of order `|α|` suffices.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L814-L834
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L814-L834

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

theorem SYK.GaussianChaos.hermite_coefficient_ibp (α : ι → ℕ)
    {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ (↑(∑ i : ι, α i)) f)
    (hgrowth : ∀ η : ι → ℕ, η ≤ α → ∃ C : ℝ, 0 < C ∧ ∀ g,
      |partialMulti η f g| ≤
        C * Real.exp (C * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    (∫ g, hermiteMulti α g * f g ∂gaussianCouplings ι) =
      ∫ g, partialMulti α f g ∂gaussianCouplings ι := by sorry
