-- Prove2me | Theorems.hex_39.hex_ee.Thm_SoberonConvexBody_supportBody_walsh_linearRadialSet_le
-- name    : SoberonConvexBody.supportBody_walsh_linearRadialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:11:23.342753+00:00
-- url     : https://prove2.me/theorems/39ee9eec-d6f1-42da-9f53-5ed18c9e4809
-- title:
--   Soberon Convex Body: support Body walsh linear Radial Set le
-- statement:
--   Consequently every Walsh coefficient of the Wulff body differs from that
--   of the first-order radial model by `O(eps^2)`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L292-L331
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L292-L331

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.supportBody_walsh_linearRadialSet_le
    {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ supportBody tau eps)
    (houter : supportBody tau eps ⊆ linearRadialSet tau eps)
    (c : HyperplaneCfg) (I : Walsh4.Index) :
    |walsh (supportMeasure tau eps) c I -
      walsh (volume.restrict (linearRadialSet tau eps)) c I| ≤
      128 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
