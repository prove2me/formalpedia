-- Prove2me | Theorems.hex_41.hex_0f.Thm_SoberonConvexBody_Tensors_obstruction_eq_zero_iff
-- name    : SoberonConvexBody.Tensors.obstruction_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:54.51714+00:00
-- url     : https://prove2.me/theorems/410f5a00-7c68-5a9b-a19f-344fca8d4f44
-- title:
--   Tensors: obstruction eq zero iff
-- statement:
--   Evaluating the five coordinates characterizes the zero vector.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L113-L134
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L113-L134

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)

theorem SoberonConvexBody.Tensors.obstruction_eq_zero_iff (tau : Real) (q : Fin 4 -> E4) :
    obstruction tau q = 0 <->
      A tau (q 1) (q 2) (q 3) = 0 /\
      A tau (q 0) (q 2) (q 3) = 0 /\
      A tau (q 0) (q 1) (q 3) = 0 /\
      A tau (q 0) (q 1) (q 2) = 0 /\
      B (q 0) (q 1) (q 2) (q 3) = 0 := by sorry
