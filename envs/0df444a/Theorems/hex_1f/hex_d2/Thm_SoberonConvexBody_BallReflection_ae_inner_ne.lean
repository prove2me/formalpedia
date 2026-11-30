-- Prove2me | Theorems.hex_1f.hex_d2.Thm_SoberonConvexBody_BallReflection_ae_inner_ne
-- name    : SoberonConvexBody.BallReflection.ae_inner_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:54:59.291187+00:00
-- url     : https://prove2.me/theorems/1fd2fb4e-66ac-5715-93d5-c0fa56956440
-- title:
--   Ball Reflection: ae inner ne
-- statement:
--   The Ball Reflection construction uses the ae inner ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L67-L71
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L67-L71

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.ae_inner_ne (a : E4) (ha : a ≠ 0) (t : Real) :
    ∀ᵐ x ∂ballMeasure, inner Real x a ≠ t := by sorry
