-- Prove2me | Theorems.hex_42.hex_5d.Thm_GlobalTheory_Col_Interp_cancel_prime
-- name    : GlobalTheory.Col.Interp.cancel_prime
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:39:38.316075+00:00
-- url     : https://prove2.me/theorems/425d7221-d746-5586-bb08-3e646f1adf61
-- title:
--   Interp: cancel prime
-- statement:
--   The Interp construction uses the cancel prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L42-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/XMulMemSpanOfColemanLevels.lean#L42-L66

import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_3c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_XMulMemSpanOfColemanLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Col PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Interp
variable {R : Type} [CommRing R]

theorem GlobalTheory.Col.Interp.cancel_prime [IsDomain R] {q : R} (hq : Prime q) {f : PowerSeries R}
    (hf : PowerSeries.map (Ideal.Quotient.mk (Ideal.span {q})) f ≠ 0)
    {B s t : PowerSeries R} (m : ℕ)
    (h : C q * B = C q ^ (m + 1) * s + f * t) : ∃ t', B = C q ^ m * s + f * t' := by sorry
