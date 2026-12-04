-- Prove2me | Theorems.hex_05.hex_c6.Thm_P2M_GlobalTheory_UnramReps_le_ofAdd_neg_one_of_lt_one__ae202a787fa3
-- name    : P2M_GlobalTheory_UnramReps_le_ofAdd_neg_one_of_lt_one__ae202a787fa3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:51:11.862311+00:00
-- url     : https://prove2.me/theorems/05c6df81-30ec-5f18-aa86-bcb829bc06ba
-- title:
--   P2 M Global Theory Unram Reps le of Add neg one of lt one  ae202a787fa3: P2 M Global Theory Unram Reps le of Add neg one of lt one  ae202a787fa3
-- statement:
--   The P2 M Global Theory Unram Reps le of Add neg one of lt one  ae202a787fa3 construction uses the P2 M Global Theory Unram Reps le of Add neg one of lt one  ae202a787fa3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteRepresentativesModUniformizerPow.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsFiniteRepresentativesModUniformizerPow.lean#L13-L22

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_eb.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFiniteRepresentativesModUniformizerPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.UnramReps
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem P2M_GlobalTheory_UnramReps_le_ofAdd_neg_one_of_lt_one__ae202a787fa3 {y : WithZero (Multiplicative ℤ)} (h : y < 1) :
    y ≤ ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by sorry

alias «GlobalTheory».«UnramReps».«le_ofAdd_neg_one_of_lt_one'» := P2M_GlobalTheory_UnramReps_le_ofAdd_neg_one_of_lt_one__ae202a787fa3
