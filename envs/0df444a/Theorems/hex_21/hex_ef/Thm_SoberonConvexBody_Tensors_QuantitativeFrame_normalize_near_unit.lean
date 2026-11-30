-- Prove2me | Theorems.hex_21.hex_ef.Thm_SoberonConvexBody_Tensors_QuantitativeFrame_normalize_near_unit
-- name    : SoberonConvexBody.Tensors.QuantitativeFrame.normalize_near_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:10:28.853544+00:00
-- url     : https://prove2.me/theorems/21ef1c6f-e0a8-40e8-a255-37357af6f899
-- title:
--   Quantitative Frame: normalize near unit
-- statement:
--   The Quantitative Frame construction uses the normalize near unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L22-L42
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/QuantitativeFrame.lean#L22-L42

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame

theorem SoberonConvexBody.Tensors.QuantitativeFrame.normalize_near_unit (v u : E4) (a : Real)
    (hu : norm u = 1) (hclose : norm (v-u) ≤ a) (ha : a < 1) :
    norm (normalize v) = 1 ∧ norm (normalize v-u) ≤ 2*a := by sorry
