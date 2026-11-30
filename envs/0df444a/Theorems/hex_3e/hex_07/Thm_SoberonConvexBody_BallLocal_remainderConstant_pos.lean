-- Prove2me | Theorems.hex_3e.hex_07.Thm_SoberonConvexBody_BallLocal_remainderConstant_pos
-- name    : SoberonConvexBody.BallLocal.remainderConstant_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:51:27.316546+00:00
-- url     : https://prove2.me/theorems/3e07256b-899d-5d40-99ae-2565d974f776
-- title:
--   Ball Local: remainder Constant pos
-- statement:
--   The Ball Local construction uses the remainder Constant pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L59-L62
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallLocal.lean#L59-L62

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid

theorem SoberonConvexBody.BallLocal.remainderConstant_pos : 0 < remainderConstant := by sorry
