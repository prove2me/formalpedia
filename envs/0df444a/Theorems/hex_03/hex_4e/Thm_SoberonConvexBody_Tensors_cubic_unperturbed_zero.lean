-- Prove2me | Theorems.hex_03.hex_4e.Thm_SoberonConvexBody_Tensors_cubic_unperturbed_zero
-- name    : SoberonConvexBody.Tensors.cubic_unperturbed_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:34:50.961376+00:00
-- url     : https://prove2.me/theorems/034e08d4-daab-5189-823a-2a7b5eb4a54b
-- title:
--   Tensors: cubic unperturbed zero
-- statement:
--   The Tensors construction uses the cubic unperturbed zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L92-L99
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/TensorZeroClassification.lean#L92-L99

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

theorem SoberonConvexBody.Tensors.cubic_unperturbed_zero (q : Fin 4 -> E4)
    (hz : obstruction 0 q = 0) (i j k : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    q i 0 * mForm (q j) (q k) + q j 0 * mForm (q i) (q k) +
      q k 0 * mForm (q i) (q j) = 0 := by sorry
