-- Prove2me | Theorems.hex_08.hex_83.Thm_GlobalTheory_UnitaryTrick_position_lie
-- name    : GlobalTheory.UnitaryTrick.position_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:49:07.400806+00:00
-- url     : https://prove2.me/theorems/088336a5-52e6-514a-81fa-270379f074a4
-- title:
--   Unitary Trick: position lie
-- statement:
--   The Unitary Trick construction uses the position lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L116-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HighestWeightModuleUnitaryForm.lean#L116-L127

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_ab.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightModuleUnitaryForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
open Matrix
open scoped Kronecker
open GlobalTheory GlobalTheory.UnitaryTrick
variable {R S : ℕ}
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem GlobalTheory.UnitaryTrick.position_lie (Y Z : Matrix I I ℂ) :
    (∑ i : K, intersection_update_fsHerm_neg_one i) (Y * Z - Z * Y) = (∑ i : K, intersection_update_fsHerm_neg_one i) Y * (∑ i : K, intersection_update_fsHerm_neg_one i) Z -
      (∑ i : K, intersection_update_fsHerm_neg_one i) Z * (∑ i : K, intersection_update_fsHerm_neg_one i) Y := by sorry
