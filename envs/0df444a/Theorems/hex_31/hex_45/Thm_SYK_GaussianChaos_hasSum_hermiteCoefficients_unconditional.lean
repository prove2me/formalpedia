-- Prove2me | Theorems.hex_31.hex_45.Thm_SYK_GaussianChaos_hasSum_hermiteCoefficients_unconditional
-- name    : SYK.GaussianChaos.hasSum_hermiteCoefficients_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:19.748322+00:00
-- url     : https://prove2.me/theorems/31458b15-4bf9-5fde-8784-d136ad34ab7c
-- title:
--   Gaussian Chaos: has Sum hermite Coefficients unconditional
-- statement:
--   The factorial-coefficient Hermite expansion converges in Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L246-L251
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L246-L251

module
public import Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_b3.hex_2f.Def_SYK_Probability_GaussianMomentDetermination
public import Definitions.hex_1e.hex_cf.Def_SYK_Probability_GaussianChaos_PolynomialDensity
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open SYK.Probability
open SYK SYK.GaussianChaos

theorem SYK.GaussianChaos.hasSum_hermiteCoefficients_unconditional {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι)) :
    HasSum (fun α : ι → ℕ =>
      (⟪hermiteLp α, f⟫_ℝ /
        ∏ i : ι, ((α i).factorial : ℝ)) • hermiteLp α) f := by sorry
