-- Prove2me | Theorems.hex_09.hex_a2.Thm_GlobalTheory_JointHarm_exists_length_of_antitone
-- name    : GlobalTheory.JointHarm.exists_length_of_antitone
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:01.154132+00:00
-- url     : https://prove2.me/theorems/09a2abd8-2e1d-5732-9b30-8c8f9e068876
-- title:
--   Joint Harm: exists length of antitone
-- statement:
--   The Joint Harm construction uses the exists length of antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L7-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L7-L15

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_13.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LengthAddLeOfDisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm

theorem GlobalTheory.JointHarm.exists_length_of_antitone {α : ℕ → ℕ} (hα : Antitone α) {m : ℕ}
    (hm : ∀ i, m ≤ i → α i = 0) : ∃ t, t ≤ m ∧ ∀ i, α i = 0 ↔ t ≤ i := by sorry
