-- Prove2me | Theorems.hex_02.hex_b0.Thm_SoberonConvexBody_Tensors_isOpen_tensorZeroNeighborhood
-- name    : SoberonConvexBody.Tensors.isOpen_tensorZeroNeighborhood
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:06.640399+00:00
-- url     : https://prove2.me/theorems/02b0cbe9-11b6-56e4-aa43-8da1eea85832
-- title:
--   Tensors: is Open tensor Zero Neighborhood
-- statement:
--   The Tensors construction uses the is Open tensor Zero Neighborhood property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L19-L25
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L19-L25

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.isOpen_tensorZeroNeighborhood : IsOpen tensorZeroNeighborhood := by sorry
