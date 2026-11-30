-- Prove2me | Theorems.hex_1c.hex_bc.Thm_SYK_GaussianChaos_mvPolynomialLp_dense
-- name    : SYK.GaussianChaos.mvPolynomialLp_dense
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:00.431631+00:00
-- url     : https://prove2.me/theorems/1cbc28dc-a114-510a-803c-2676e9ff404b
-- title:
--   Gaussian Chaos: mv Polynomial Lp dense
-- statement:
--   Real multivariate polynomial classes are dense in finite product Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L218-L237
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/PolynomialDensity.lean#L218-L237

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

theorem SYK.GaussianChaos.mvPolynomialLp_dense {ι : Type*} [Fintype ι] :
    (Submodule.span ℝ (Set.range (mvPolynomialLp (ι := ι)))).topologicalClosure = ⊤ := by sorry
