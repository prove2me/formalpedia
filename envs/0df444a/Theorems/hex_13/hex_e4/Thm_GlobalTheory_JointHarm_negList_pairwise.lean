-- Prove2me | Theorems.hex_13.hex_e4.Thm_GlobalTheory_JointHarm_negList_pairwise
-- name    : GlobalTheory.JointHarm.negList_pairwise
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:13:39.358423+00:00
-- url     : https://prove2.me/theorems/13e4d647-d231-55be-9c14-3f1d052fbd24
-- title:
--   Joint Harm: neg List pairwise
-- statement:
--   The Joint Harm construction uses the neg List pairwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L59-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LengthAddLeOfDisjoint.lean#L59-L64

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

theorem GlobalTheory.JointHarm.negList_pairwise {β : ℕ → ℕ} (hβ : Antitone β) (t : ℕ) :
    (negList β t).Pairwise (· ≥ ·) := by sorry
