-- Prove2me | Theorems.hex_06.hex_00.Thm_SoberonConvexBody_BallReflection_integrable_abs_bounded
-- name    : SoberonConvexBody.BallReflection.integrable_abs_bounded
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:59.363461+00:00
-- url     : https://prove2.me/theorems/060007ea-9188-56ef-b15c-da0ceed9291d
-- title:
--   Ball Reflection: integrable abs bounded
-- statement:
--   The Ball Reflection construction uses the integrable abs bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L132-L136
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L132-L136

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.integrable_abs_bounded (f : E4 -> Real) (hf : Measurable f)
    (M : Real) (hb : forall x, |f x| ≤ M) : Integrable f ballMeasure := by sorry
