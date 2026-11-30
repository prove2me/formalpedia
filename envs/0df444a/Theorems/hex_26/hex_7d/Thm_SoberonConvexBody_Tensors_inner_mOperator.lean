-- Prove2me | Theorems.hex_26.hex_7d.Thm_SoberonConvexBody_Tensors_inner_mOperator
-- name    : SoberonConvexBody.Tensors.inner_mOperator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:03.296115+00:00
-- url     : https://prove2.me/theorems/267d6d8c-81fd-4aa8-b555-f5a60233d3c4
-- title:
--   Tensors: inner m Operator
-- statement:
--   The Tensors construction uses the inner m Operator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L36-L39
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L36-L39

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.inner_mOperator (x y : E4) :
    inner Real x (mOperator y) = mForm x y := by sorry
