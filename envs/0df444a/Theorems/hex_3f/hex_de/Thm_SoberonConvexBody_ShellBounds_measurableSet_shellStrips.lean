-- Prove2me | Theorems.hex_3f.hex_de.Thm_SoberonConvexBody_ShellBounds_measurableSet_shellStrips
-- name    : SoberonConvexBody.ShellBounds.measurableSet_shellStrips
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:46:33.622512+00:00
-- url     : https://prove2.me/theorems/3fde37fd-61cd-5fe4-900a-3321b22b831c
-- title:
--   Shell Bounds: measurable Set shell Strips
-- statement:
--   The Shell Bounds construction uses the measurable Set shell Strips property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L117-L132
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/ShellBounds.lean#L117-L132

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

theorem SoberonConvexBody.ShellBounds.measurableSet_shellStrips (a b : Real) (q : Fin 4 -> E4) (h : Real) :
    MeasurableSet (shellStrips a b q h) := by sorry
