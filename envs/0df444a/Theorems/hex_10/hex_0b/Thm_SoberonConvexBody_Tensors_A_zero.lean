-- Prove2me | Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
-- name    : SoberonConvexBody.Tensors.A_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:12.371637+00:00
-- url     : https://prove2.me/theorems/100b87dd-7aad-5d9e-938a-fcbfc16be650
-- title:
--   Tensors: A zero
-- statement:
--   The Tensors construction uses the A zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L109-L110
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L109-L110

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

theorem SoberonConvexBody.Tensors.A_zero (x y z : E4) : A 0 x y z = A0 x y z := by sorry
