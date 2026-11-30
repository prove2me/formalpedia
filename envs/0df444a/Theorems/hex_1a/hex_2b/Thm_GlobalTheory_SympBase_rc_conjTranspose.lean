-- Prove2me | Theorems.hex_1a.hex_2b.Thm_GlobalTheory_SympBase_rc_conjTranspose
-- name    : GlobalTheory.SympBase.rc_conjTranspose
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:58.297598+00:00
-- url     : https://prove2.me/theorems/1a2b166d-04cf-5901-9379-8b98e656a54c
-- title:
--   Symp Base: rc conj Transpose
-- statement:
--   The Symp Base construction uses the rc conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L39-L40

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}

theorem GlobalTheory.SympBase.rc_conjTranspose {m n : Type} (M : Matrix m n ℝ) : (rc M)ᴴ = (rc M)ᵀ := by sorry
