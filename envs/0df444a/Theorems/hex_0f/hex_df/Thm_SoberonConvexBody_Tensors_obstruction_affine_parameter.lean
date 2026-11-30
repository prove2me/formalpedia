-- Prove2me | Theorems.hex_0f.hex_df.Thm_SoberonConvexBody_Tensors_obstruction_affine_parameter
-- name    : SoberonConvexBody.Tensors.obstruction_affine_parameter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:11.822816+00:00
-- url     : https://prove2.me/theorems/0fdf0901-ae65-4add-b74c-e9eee79ab5f7
-- title:
--   Tensors: obstruction affine parameter
-- statement:
--   The Tensors construction uses the obstruction affine parameter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L74-L79
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L74-L79

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.obstruction_affine_parameter (tau : Real) (q : Fin 4 -> E4) :
    obstruction tau q = obstruction 0 q + tau • tensorPerturbation q := by sorry
