-- Prove2me | Theorems.hex_1f.hex_24.Thm_SoberonConvexBody_Tensors_B_smul_3
-- name    : SoberonConvexBody.Tensors.B_smul_3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:43.349974+00:00
-- url     : https://prove2.me/theorems/1f249245-38e7-5b00-82bc-fc349354c8ab
-- title:
--   Tensors: B smul 3
-- statement:
--   The Tensors construction uses the B smul 3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L77-L80
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L77-L80

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_smul_3 (a : Real) (w x y z : E4) :
    B w x (a • y) z = a * B w x y z := by sorry
