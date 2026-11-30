-- Prove2me | Theorems.hex_20.hex_c6.Thm_SYK_GaussianChaos_gaussianLpPi_eq_zero_of_dual_moments_zero
-- name    : SYK.GaussianChaos.gaussianLpPi_eq_zero_of_dual_moments_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:05.258601+00:00
-- url     : https://prove2.me/theorems/20c69e7b-cbb9-5a63-b7f7-d3c981cdb414
-- title:
--   Gaussian Chaos: gaussian Lp Pi eq zero of dual moments zero
-- statement:
--   Vanishing moments along every linear observable force a finite product
--   Gaussian `L²` class to vanish.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L161-L189
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L161-L189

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

theorem SYK.GaussianChaos.gaussianLpPi_eq_zero_of_dual_moments_zero {ι : Type*} [Fintype ι]
    (f : Lp ℝ 2 (gaussianCouplings ι))
    (horth : ∀ (L : StrongDual ℝ (ι → ℝ)) (n : ℕ),
      ∫ g, f g * (L g) ^ n ∂gaussianCouplings ι = 0) :
    f = 0 := by sorry
