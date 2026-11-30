-- Prove2me | Theorems.hex_18.hex_6c.Thm_SoberonConvexBody_Tensors_signAverage4_high023
-- name    : SoberonConvexBody.Tensors.signAverage4_high023
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:01:46.667322+00:00
-- url     : https://prove2.me/theorems/186c80d1-fef9-549c-bc13-31b9d2b52397
-- title:
--   Tensors: sign Average4 high023
-- statement:
--   Parity extraction for the coordinate set 023.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorParity.lean#L45-L57
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorParity.lean#L45-L57

import Definitions.hex_c9.hex_28.Def_SoberonConvexBody_TensorMultilinear
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.signAverage4_high023 (tau : Real) (q : Fin 4 -> E4)
    (a b c d : Real) :
    signAverage4 (fun s0 s1 s2 s3 =>
      (s0 * s2 * s3) * tensorPolynomial tau
        (linearCombination4 q (s0 * a) (s1 * b) (s2 * c) (s3 * d))) =
      6 * (a * c * d) * A tau (q 0) (q 2) (q 3) := by sorry
