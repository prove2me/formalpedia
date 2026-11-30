-- Prove2me | Theorems.hex_36.hex_3b.Thm_GlobalTheory_TauPeriod_le_norm_ex_sub_one
-- name    : GlobalTheory.TauPeriod.le_norm_ex_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:33:08.754978+00:00
-- url     : https://prove2.me/theorems/363b495b-b679-44b5-baeb-034c9066d405
-- title:
--   Tau Period: le norm ex sub one
-- statement:
--   The Tau Period construction uses the le norm ex sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L16-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterBoundedAwayOne.lean#L16-L38

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_86.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SummableExpNegL1Norm
import Definitions.hex_46.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterBoundedAwayOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TauPeriod Complex
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TauPeriod

theorem GlobalTheory.TauPeriod.le_norm_ex_sub_one {g : ℕ} (n : Fin g → ℤ) (z : Fin g → ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ε ≤ |∑ i, (n i : ℝ) * (z i).im|) :
    1 - Real.exp (-(2 * π * ε)) ≤ ‖ex n z - 1‖ := by sorry
