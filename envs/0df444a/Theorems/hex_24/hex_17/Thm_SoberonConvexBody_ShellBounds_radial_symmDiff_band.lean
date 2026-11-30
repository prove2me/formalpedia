-- Prove2me | Theorems.hex_24.hex_17.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_band
-- name    : SoberonConvexBody.ShellBounds.radial_symmDiff_band
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:45.842423+00:00
-- url     : https://prove2.me/theorems/241791db-13f3-50f5-a893-b773a07f4684
-- title:
--   Shell Bounds: radial symm Diff band
-- statement:
--   Points where the radial body differs from the ball lie in the explicit
--   annulus. Strictness at the inner boundary is retained.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L168-L195
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L168-L195

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.radial_symmDiff_band (tau eps B : Real) (hB : 0 < B)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    {x : E4} (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) :
    1 - |eps| * B < norm x ^ 4 ∧ norm x ^ 4 ≤ 1 + |eps| * B := by sorry
