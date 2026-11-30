-- Prove2me | Theorems.hex_01.hex_65.Thm_SoberonConvexBody_ShellBounds_norm_five_le
-- name    : SoberonConvexBody.ShellBounds.norm_five_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:19.554138+00:00
-- url     : https://prove2.me/theorems/016553d3-1c70-53a7-abd0-ef53c29b38c6
-- title:
--   Shell Bounds: norm five le
-- statement:
--   The Shell Bounds construction uses the norm five le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L223-L234
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellStability.lean#L223-L234

import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry

theorem SoberonConvexBody.ShellBounds.norm_five_le (v : E5) (a : Real) (ha : 0 ≤ a)
    (hcoord : forall i, |v i| ≤ a) : norm v ≤ 5*a := by sorry
