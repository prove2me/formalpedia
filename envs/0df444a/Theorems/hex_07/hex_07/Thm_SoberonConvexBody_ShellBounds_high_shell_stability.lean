-- Prove2me | Theorems.hex_07.hex_07.Thm_SoberonConvexBody_ShellBounds_high_shell_stability
-- name    : SoberonConvexBody.ShellBounds.high_shell_stability
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:53:46.557424+00:00
-- url     : https://prove2.me/theorems/0707463a-44f7-4aa7-abe0-be49e79b713c
-- title:
--   Shell Bounds: high shell stability
-- statement:
--   The named estimate used by the original expansion theorem.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L237-L271
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L237-L271

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.high_shell_stability (tau M : Real) (hM : 0 < M) :
    ∃ eps0 C : Real, 0 < eps0 ∧ 0 < C ∧
      forall eps c q, |eps| < eps0 -> UnitCfg c -> Tensors.IsONFrame q ->
        (forall i, |c.offset i| ≤ M*|eps|) ->
        (forall i, norm (c.normal i - q i) ≤ M*|eps|) ->
        norm ((highWalsh (radialMeasure tau eps) c -
          highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) c) -
          (highWalsh (radialMeasure tau eps) ⟨q, fun _ => 0⟩ -
          highWalsh (volume.restrict (Metric.closedBall (0 : E4) 1)) ⟨q, fun _ => 0⟩))
          ≤ C*eps^2 := by sorry
