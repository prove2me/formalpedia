-- Prove2me | Theorems.hex_07.hex_0c.Thm_SYK_GaussianChaos_gaussianExpDual_memLp_two
-- name    : SYK.GaussianChaos.gaussianExpDual_memLp_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:07.513777+00:00
-- url     : https://prove2.me/theorems/070c61f4-17b2-5120-b11c-48fc13b4d5ae
-- title:
--   Gaussian Chaos: gaussian Exp Dual mem Lp two
-- statement:
--   The exponential of any continuous linear Gaussian observable belongs to `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L27-L43
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L27-L43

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

theorem SYK.GaussianChaos.gaussianExpDual_memLp_two {ι : Type*} [Fintype ι]
    (L : StrongDual ℝ (ι → ℝ)) (t : ℝ) :
    MemLp (fun g : ι → ℝ => Real.exp (t * L g)) 2 (gaussianCouplings ι) := by sorry
