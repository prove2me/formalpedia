-- Prove2me | Theorems.hex_27.hex_08.Thm_SoberonConvexBody_Tensors_quartet_ne_zero_of_four_active
-- name    : SoberonConvexBody.Tensors.quartet_ne_zero_of_four_active
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:55:13.66848+00:00
-- url     : https://prove2.me/theorems/2708451b-acca-5b9b-b65d-40e9c9b60f34
-- title:
--   Tensors: quartet ne zero of four active
-- statement:
--   Four cubic equations with four nonzero linear coordinates force the
--   quartic pairing to be nonzero. This is the sum-of-squares part of the
--   unperturbed zero classification.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L30-L74
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L30-L74

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.quartet_ne_zero_of_four_active
    (a b c d m01 m02 m03 m12 m13 m23 : Real)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h012 : a * m12 + b * m02 + c * m01 = 0)
    (h013 : a * m13 + b * m03 + d * m01 = 0)
    (h023 : a * m23 + c * m03 + d * m02 = 0)
    (h123 : b * m23 + c * m13 + d * m12 = 0) :
    (m01 + a * b) * (m23 + c * d) +
      (m02 + a * c) * (m13 + b * d) +
      (m03 + a * d) * (m12 + b * c) ≠ 0 := by sorry
