-- Prove2me | Theorems.hex_44.hex_98.Thm_SoberonConvexBody_Tensors_mForm_smul_left
-- name    : SoberonConvexBody.Tensors.mForm_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:01.58726+00:00
-- url     : https://prove2.me/theorems/4498a860-fb14-5208-8663-fb7e10ca4ea6
-- title:
--   Tensors: m Form smul left
-- statement:
--   The Tensors construction uses the m Form smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L23-L26
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L23-L26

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

theorem SoberonConvexBody.Tensors.mForm_smul_left (a : Real) (x y : E4) :
    mForm (a • x) y = a * mForm x y := by sorry
