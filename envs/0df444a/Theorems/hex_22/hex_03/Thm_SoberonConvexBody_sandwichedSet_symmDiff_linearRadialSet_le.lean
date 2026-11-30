-- Prove2me | Theorems.hex_22.hex_03.Thm_SoberonConvexBody_sandwichedSet_symmDiff_linearRadialSet_le
-- name    : SoberonConvexBody.sandwichedSet_symmDiff_linearRadialSet_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:38.149742+00:00
-- url     : https://prove2.me/theorems/22037f5a-9a2c-5a0b-af7c-801968f3fa8d
-- title:
--   Soberon Convex Body: sandwiched Set symm Diff linear Radial Set le
-- statement:
--   Any set lying between the shrunken and unshrunk linear radial models
--   has `O(eps^2)` symmetric difference from the latter.  This is the generic
--   homothety lemma used both for the Wulff body and for Soberon's exact radial
--   model.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L206-L274
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/WulffVolume.lean#L206-L274

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise

theorem SoberonConvexBody.sandwichedSet_symmDiff_linearRadialSet_le
    {B : Set E4} {tau eps M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1)
    (hinner : shrunkenLinearRadialSet tau eps D ⊆ B)
    (houter : B ⊆ linearRadialSet tau eps) :
    volume.real (symmDiff B (linearRadialSet tau eps)) ≤
      8 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by sorry
