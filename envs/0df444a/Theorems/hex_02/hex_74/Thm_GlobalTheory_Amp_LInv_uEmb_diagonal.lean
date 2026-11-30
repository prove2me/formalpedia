-- Prove2me | Theorems.hex_02.hex_74.Thm_GlobalTheory_Amp_LInv_uEmb_diagonal
-- name    : GlobalTheory.Amp.LInv.uEmb_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:18:52.075135+00:00
-- url     : https://prove2.me/theorems/0274ce92-ef4d-5d65-9db2-0d544f6efc48
-- title:
--   LInv: u Emb diagonal
-- statement:
--   The LInv construction uses the u Emb diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L107-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MajorantFlagLengthsInvarianceTorusPositivity.lean#L107-L161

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

theorem GlobalTheory.Amp.LInv.uEmb_diagonal (a : Fin r → ℂ) (ha : ∀ b, a b ≠ 0) :
    ∃ d : Fin (2 * r + k + 1) → ℂ, uEmb k r (Matrix.diagonal a) = Matrix.diagonal d ∧ (∀ i, d i ≠ 0) ∧
      ∀ b, d (eI k r b) = a b := by sorry
