-- Prove2me | Theorems.hex_36.hex_bc.Thm_SoberonConvexBody_ShellBounds_radial_symmDiff_norm_bounds
-- name    : SoberonConvexBody.ShellBounds.radial_symmDiff_norm_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:48:40.417246+00:00
-- url     : https://prove2.me/theorems/36bc03d3-9736-4d1d-b114-2935bb72e29c
-- title:
--   Shell Bounds: radial symm Diff norm bounds
-- statement:
--   The Shell Bounds construction uses the radial symm Diff norm bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L197-L211
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L197-L211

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

theorem SoberonConvexBody.ShellBounds.radial_symmDiff_norm_bounds (tau eps B : Real) (hB : 0 < B)
    (hsmall : |eps| * B ≤ 1/2)
    (hbound : forall u : E4, norm u = 1 -> |angularPerturbation tau u| ≤ B)
    {x : E4} (hx : x ∈ symmDiff (radialSet tau eps) (Metric.closedBall (0 : E4) 1)) :
    (1/2 : Real) < norm x ∧ norm x ≤ 2 := by sorry
