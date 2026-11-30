-- Prove2me | Theorems.hex_30.hex_a7.Thm_SoberonConvexBody_Tensors_cubic_residual_elimination
-- name    : SoberonConvexBody.Tensors.cubic_residual_elimination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:29.216487+00:00
-- url     : https://prove2.me/theorems/30a7d8a7-2cba-40c4-a0cd-724b06156246
-- title:
--   Tensors: cubic residual elimination
-- statement:
--   Exact elimination identity behind the local perturbation argument.
--   The four tensor residuals have not been assumed to vanish.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L203-L210
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroAlgebra.lean#L203-L210

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors

theorem SoberonConvexBody.Tensors.cubic_residual_elimination
    (a b c d m01 m02 m03 m12 m13 m23 : Real) :
    a * (b * m23 + c * m13 + d * m12) =
      b * (a * m23 + c * m03 + d * m02) +
      c * (a * m13 + b * m03 + d * m01) +
      d * (a * m12 + b * m02 + c * m01) -
      2 * (b * c * m03 + b * d * m02 + c * d * m01) := by sorry
