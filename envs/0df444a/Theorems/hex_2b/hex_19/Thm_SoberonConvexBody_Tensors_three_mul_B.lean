-- Prove2me | Theorems.hex_2b.hex_19.Thm_SoberonConvexBody_Tensors_three_mul_B
-- name    : SoberonConvexBody.Tensors.three_mul_B
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:02.102452+00:00
-- url     : https://prove2.me/theorems/2b193b0d-afd2-43f4-9dc9-3bde97acf06d
-- title:
--   Tensors: three mul B
-- statement:
--   Four-linear polarization identity for the quartic.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L82-L88
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorDefs.lean#L82-L88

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

theorem SoberonConvexBody.Tensors.three_mul_B (q0 q1 q2 q3 : E4) :
    3 * B q0 q1 q2 q3 =
      nForm q0 q1 * nForm q2 q3 +
      nForm q0 q2 * nForm q1 q3 +
      nForm q0 q3 * nForm q1 q2 := by sorry
