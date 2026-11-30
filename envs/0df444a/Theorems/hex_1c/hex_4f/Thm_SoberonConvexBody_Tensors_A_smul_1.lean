-- Prove2me | Theorems.hex_1c.hex_4f.Thm_SoberonConvexBody_Tensors_A_smul_1
-- name    : SoberonConvexBody.Tensors.A_smul_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:10.639588+00:00
-- url     : https://prove2.me/theorems/1c4f7fbd-f7db-5296-ba05-c33c7f27763a
-- title:
--   Tensors: A smul 1
-- statement:
--   The Tensors construction uses the A smul 1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L17-L20
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L17-L20

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.A_smul_1 (tau : Real) (a : Real) (x y z : E4) :
    A tau (a • x) y z = a * A tau x y z := by sorry
