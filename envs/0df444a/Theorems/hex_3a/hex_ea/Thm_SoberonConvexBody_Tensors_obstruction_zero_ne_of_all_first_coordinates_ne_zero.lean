-- Prove2me | Theorems.hex_3a.hex_ea.Thm_SoberonConvexBody_Tensors_obstruction_zero_ne_of_all_first_coordinates_ne_zero
-- name    : SoberonConvexBody.Tensors.obstruction_zero_ne_of_all_first_coordinates_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:13.641131+00:00
-- url     : https://prove2.me/theorems/3aeae389-9897-5b0a-a855-05796a5ede3d
-- title:
--   Tensors: obstruction zero ne of all first coordinates ne zero
-- statement:
--   The all-active case of the zero classification, specialized to the
--   actual tensors and the actual obstruction vector. Orthonormality is not
--   needed in this case.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L170-L199
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L170-L199

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.obstruction_zero_ne_of_all_first_coordinates_ne_zero
    (q : Fin 4 -> E4) (hactive : forall i, q i 0 ≠ 0) :
    obstruction 0 q ≠ 0 := by sorry
