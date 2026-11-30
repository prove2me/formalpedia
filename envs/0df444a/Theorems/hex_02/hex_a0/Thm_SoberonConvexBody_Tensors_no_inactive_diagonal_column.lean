-- Prove2me | Theorems.hex_02.hex_a0.Thm_SoberonConvexBody_Tensors_no_inactive_diagonal_column
-- name    : SoberonConvexBody.Tensors.no_inactive_diagonal_column
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:35:08.590235+00:00
-- url     : https://prove2.me/theorems/02a03392-fb4d-54b8-b31c-93d452505c60
-- title:
--   Tensors: no inactive diagonal column
-- statement:
--   A diagonal column of M perpendicular to e0 would be a forbidden eigenvector.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L60-L74
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L60-L74

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Tensors.no_inactive_diagonal_column (q : Fin 4 -> E4) (hq : IsONFrame q)
    (j : Fin 4) (hc : q j 0 = 0)
    (hm : forall i, i ≠ j -> mForm (q i) (q j) = 0) : False := by sorry
