-- Prove2me | Theorems.hex_48.hex_ad.Thm_SoberonConvexBody_BallReflection_single_integral_negate
-- name    : SoberonConvexBody.BallReflection.single_integral_negate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:29.192934+00:00
-- url     : https://prove2.me/theorems/48adaa34-adee-50b1-b51d-9b0bd538ea7b
-- title:
--   Ball Reflection: single integral negate
-- statement:
--   The Ball Reflection construction uses the single integral negate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L227-L234
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L227-L234

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.single_integral_negate (a : E4) (ha : a ≠ 0) (t : Real) :
    (∫ x, single (-a) (-t) x ∂ballMeasure) = -(∫ x, single a t x ∂ballMeasure) := by sorry
