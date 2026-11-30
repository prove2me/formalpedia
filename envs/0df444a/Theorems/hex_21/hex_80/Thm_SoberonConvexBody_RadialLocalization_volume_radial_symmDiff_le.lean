-- Prove2me | Theorems.hex_21.hex_80.Thm_SoberonConvexBody_RadialLocalization_volume_radial_symmDiff_le
-- name    : SoberonConvexBody.RadialLocalization.volume_radial_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:06.581503+00:00
-- url     : https://prove2.me/theorems/2180be2f-36b7-5508-a0c6-c08bf5fdbb18
-- title:
--   Radial Localization: volume radial symm Diff le
-- statement:
--   The Radial Localization construction uses the volume radial symm Diff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L16-L39
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/RadialLocalization.lean#L16-L39

import Definitions.hex_32.hex_05.Def_SoberonConvexBody_BallLocalization
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.RadialLocalization
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry ShellBounds BallLocal

theorem SoberonConvexBody.RadialLocalization.volume_radial_symmDiff_le (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u=1 -> |angularPerturbation tau u| ≤ B) :
    volume (symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1))
      ≤ ENNReal.ofReal (128*B*|eps|) := by sorry
