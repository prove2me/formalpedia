-- Prove2me | Theorems.hex_1a.hex_87.Thm_SoberonConvexBody_Tensors_tensor_zero_coordinate_sum
-- name    : SoberonConvexBody.Tensors.tensor_zero_coordinate_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:32:59.754804+00:00
-- url     : https://prove2.me/theorems/1a878c21-288c-509e-bd02-3acd3783d60a
-- title:
--   Tensors: tensor zero coordinate sum
-- statement:
--   A zero of the tensor map has a controlled sum of its three small
--   first coordinates. This is an equality, not an asymptotic hypothesis.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L137-L145
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L137-L145

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.tensor_zero_coordinate_sum (tau : Real) (q : Fin 4 -> E4)
    (hz : obstruction tau q = 0) :
    q 1 0 + q 2 0 + q 3 0 =
      localV1 q * q 1 0 + localV2 q * q 2 0 + localV3 q * q 3 0 -
        tau * localW q := by sorry
