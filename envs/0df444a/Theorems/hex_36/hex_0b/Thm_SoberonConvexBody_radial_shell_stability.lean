-- Prove2me | Theorems.hex_36.hex_0b.Thm_SoberonConvexBody_radial_shell_stability
-- name    : SoberonConvexBody.radial_shell_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:57.526735+00:00
-- url     : https://prove2.me/theorems/360b5416-5619-5d33-aaa5-274f6855f269
-- title:
--   Soberon Convex Body: radial shell stability
-- statement:
--   Moving the hyperplanes by `O(eps)` changes the shell contribution by
--   `O(eps^2)`.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L61-L74
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Geometry.lean#L61-L74

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_72.hex_73.Def_SoberonConvexBody_RadialLocalization
import Definitions.hex_88.hex_ba.Def_SoberonConvexBody_Geometry
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.radial_shell_stability
    (tau M : ℝ) (hM : 0 < M) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c q,
        |eps| < eps0 → UnitCfg c → Tensors.IsONFrame q →
        (∀ i, |c.offset i| ≤ M * |eps|) →
        (∀ i, ‖c.normal i - q i‖ ≤ M * |eps|) →
        ‖(highWalsh (radialMeasure tau eps) c -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
            highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1))
              ⟨q, fun _ => 0⟩)‖
          ≤ C * eps^2 := by sorry
