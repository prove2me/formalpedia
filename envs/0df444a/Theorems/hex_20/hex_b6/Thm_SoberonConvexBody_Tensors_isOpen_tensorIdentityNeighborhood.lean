-- Prove2me | Theorems.hex_20.hex_b6.Thm_SoberonConvexBody_Tensors_isOpen_tensorIdentityNeighborhood
-- name    : SoberonConvexBody.Tensors.isOpen_tensorIdentityNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:13.611889+00:00
-- url     : https://prove2.me/theorems/20b6fb54-8233-593c-93bc-0227dc70dbae
-- title:
--   Tensors: is Open tensor Identity Neighborhood
-- statement:
--   The Tensors construction uses the is Open tensor Identity Neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L65-L71
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L65-L71

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.isOpen_tensorIdentityNeighborhood : IsOpen tensorIdentityNeighborhood := by sorry
