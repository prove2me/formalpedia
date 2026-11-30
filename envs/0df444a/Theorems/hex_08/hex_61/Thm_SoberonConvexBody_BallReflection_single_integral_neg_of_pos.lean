-- Prove2me | Theorems.hex_08.hex_61.Thm_SoberonConvexBody_BallReflection_single_integral_neg_of_pos
-- name    : SoberonConvexBody.BallReflection.single_integral_neg_of_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:26.241287+00:00
-- url     : https://prove2.me/theorems/086198fe-43fd-521b-a53f-15fc5c6e45ae
-- title:
--   Ball Reflection: single integral neg of pos
-- statement:
--   The Ball Reflection construction uses the single integral neg of pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L196-L225
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L196-L225

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.single_integral_neg_of_pos (a : E4) (ha : norm a=1) (t : Real) (ht : 0 < t) :
    (∫ x, single a t x ∂ballMeasure) < 0 := by sorry
