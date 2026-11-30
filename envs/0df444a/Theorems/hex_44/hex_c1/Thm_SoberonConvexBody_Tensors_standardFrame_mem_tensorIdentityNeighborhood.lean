-- Prove2me | Theorems.hex_44.hex_c1.Thm_SoberonConvexBody_Tensors_standardFrame_mem_tensorIdentityNeighborhood
-- name    : SoberonConvexBody.Tensors.standardFrame_mem_tensorIdentityNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:33:09.653082+00:00
-- url     : https://prove2.me/theorems/44c19739-2b47-5c96-9301-19d82aa2449c
-- title:
--   Tensors: standard Frame mem tensor Identity Neighborhood
-- statement:
--   The Tensors construction uses the standard Frame mem tensor Identity Neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L73-L77
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorLocal.lean#L73-L77

import Definitions.hex_b2.hex_ee.Def_SoberonConvexBody_TensorZeroAlgebra
import Definitions.hex_df.hex_65.Def_SoberonConvexBody_TensorLocal
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.standardFrame_mem_tensorIdentityNeighborhood :
    standardFrame ∈ tensorIdentityNeighborhood := by sorry
