-- Prove2me | Theorems.hex_42.hex_d5.Thm_GlobalTheory_exists_span_torsionBySet_maximal
-- name    : GlobalTheory.exists_span_torsionBySet_maximal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:10.499846+00:00
-- url     : https://prove2.me/theorems/42d54e10-ba5c-549f-bf0a-5df391424a14
-- title:
--   Global Theory: exists span torsion By Set maximal
-- statement:
--   The Global Theory construction uses the exists span torsion By Set maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L58-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorsionBySetPowFreeOfCardPowNumberField.lean#L58-L92

import Mathlib
import Definitions.hex_e6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionBySetPowFreeOfCardPowNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory

theorem GlobalTheory.exists_span_torsionBySet_maximal (F : Type) [Field F] [NumberField F] (M : Type)
    [AddCommGroup M] [Module (𝓞 F) M] (w0 : Ideal (𝓞 F)) (h : ℕ) (hmax : w0.IsMaximal)
    (hne : w0 ≠ ⊥)
    (hc : Nat.card (Submodule.torsionBySet (𝓞 F) M (w0 : Set (𝓞 F))) = Nat.card (𝓞 F ⧸ w0) ^ h) :
    ∃ e : Fin h → M, (∀ i, ∀ c ∈ w0, c • e i = 0) ∧
      ∀ g : M, (∀ c ∈ w0, c • g = 0) → ∃ u : Fin h → 𝓞 F, g = ∑ i, u i • e i := by sorry
