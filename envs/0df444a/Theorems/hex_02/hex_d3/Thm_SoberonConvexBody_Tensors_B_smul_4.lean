-- Prove2me | Theorems.hex_02.hex_d3.Thm_SoberonConvexBody_Tensors_B_smul_4
-- name    : SoberonConvexBody.Tensors.B_smul_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:45.836254+00:00
-- url     : https://prove2.me/theorems/02d30247-9d72-54fb-a868-199bef4d39bb
-- title:
--   Tensors: B smul 4
-- statement:
--   The Tensors construction uses the B smul 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L87-L90
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorMultilinear.lean#L87-L90

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.B_smul_4 (a : Real) (w x y z : E4) :
    B w x y (a • z) = a * B w x y z := by sorry
