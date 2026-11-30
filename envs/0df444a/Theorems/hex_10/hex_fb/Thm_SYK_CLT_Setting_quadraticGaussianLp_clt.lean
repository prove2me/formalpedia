-- Prove2me | Theorems.hex_10.hex_fb.Thm_SYK_CLT_Setting_quadraticGaussianLp_clt
-- name    : SYK.CLT.Setting.quadraticGaussianLp_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:44.360548+00:00
-- url     : https://prove2.me/theorems/10fb0634-d408-5e1b-aeff-71ea3b9a27a5
-- title:
--   Setting: quadratic Gaussian Lp clt
-- statement:
--   The same standard Gaussian limit on the product coupling space.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L133-L151
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/QuadraticBridge.lean#L133-L151

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_9a.hex_f0.Def_SYK_CLT_Chaos_HigherChaosRemainder
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Definitions.hex_c2.hex_52.Def_SYK_CLT_Chaos_SecondChaos
public import Definitions.hex_69.hex_93.Def_SYK_CLT_Chaos_SecondChaosAsymptotic
public import Definitions.hex_39.hex_ef.Def_SYK_CLT_Chaos_ZeroChaos
public import Definitions.hex_66.hex_4e.Def_SYK_CLT_Quadratic_GaussianQuadraticCLT
public import Definitions.hex_07.hex_23.Def_SYK_Probability_DistributionTransfer
public import Definitions.hex_ea.hex_79.Def_SYK_CLT_Limit_QuadraticBridge
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace
open SYK.GaussianChaos SYK.Probability
open SYK SYK.CLT

theorem SYK.CLT.Setting.quadraticGaussianLp_clt {q : ℕ} (S : Setting q) :
    TendstoInDistribution
      (fun n => (quadraticGaussianLp (InteractionIndex (S.N n) q) :
        (InteractionIndex (S.N n) q → ℝ) → ℝ))
      atTop (fun x : ℝ => x)
      (fun n => gaussianCouplings (InteractionIndex (S.N n) q))
      (gaussianReal 0 1) := by sorry
