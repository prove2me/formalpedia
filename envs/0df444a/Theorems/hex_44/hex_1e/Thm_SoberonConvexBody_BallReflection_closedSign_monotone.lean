-- Prove2me | Theorems.hex_44.hex_1e.Thm_SoberonConvexBody_BallReflection_closedSign_monotone
-- name    : SoberonConvexBody.BallReflection.closedSign_monotone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:00.089684+00:00
-- url     : https://prove2.me/theorems/441e77d7-a42a-5261-9e89-6ba22fbd8e3c
-- title:
--   Ball Reflection: closed Sign monotone
-- statement:
--   The Ball Reflection construction uses the closed Sign monotone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L188-L194
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallReflection.lean#L188-L194

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal

theorem SoberonConvexBody.BallReflection.closedSign_monotone : Monotone closedSign := by sorry
