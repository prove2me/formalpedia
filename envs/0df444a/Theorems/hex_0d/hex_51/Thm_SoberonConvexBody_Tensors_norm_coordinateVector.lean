-- Prove2me | Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
-- name    : SoberonConvexBody.Tensors.norm_coordinateVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:41.126972+00:00
-- url     : https://prove2.me/theorems/0d51e229-81b9-54e9-a10a-5961b724d486
-- title:
--   Tensors: norm coordinate Vector
-- statement:
--   The Tensors construction uses the norm coordinate Vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L51-L52
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L51-L52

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

theorem SoberonConvexBody.Tensors.norm_coordinateVector (i : Fin 4) : ‖coordinateVector i‖ = 1 := by sorry
