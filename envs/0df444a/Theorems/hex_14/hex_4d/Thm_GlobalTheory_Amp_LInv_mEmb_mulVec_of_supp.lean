-- Prove2me | Theorems.hex_14.hex_4d.Thm_GlobalTheory_Amp_LInv_mEmb_mulVec_of_supp
-- name    : GlobalTheory.Amp.LInv.mEmb_mulVec_of_supp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:49.754137+00:00
-- url     : https://prove2.me/theorems/144d9491-3b53-551b-85e4-6a096d5f8d25
-- title:
--   LInv: m Emb mul Vec of supp
-- statement:
--   The LInv construction uses the m Emb mul Vec of supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L28-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L28-L41

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHCParamOfSetup
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LInv
open GlobalTheory.Mom.LowVec
variable {k r : ℕ}

theorem GlobalTheory.Amp.LInv.mEmb_mulVec_of_supp (m : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → v i = 0) : mEmb k r m *ᵥ v = v := by sorry
