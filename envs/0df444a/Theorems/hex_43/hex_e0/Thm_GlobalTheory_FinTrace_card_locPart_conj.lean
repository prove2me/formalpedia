-- Prove2me | Theorems.hex_43.hex_e0.Thm_GlobalTheory_FinTrace_card_locPart_conj
-- name    : GlobalTheory.FinTrace.card_locPart_conj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:24.502128+00:00
-- url     : https://prove2.me/theorems/43e0102a-1706-50ef-b0f2-8d77c8514441
-- title:
--   Fin Trace: card loc Part conj
-- statement:
--   The Fin Trace construction uses the card loc Part conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L110-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldedEqOrbitalReps.lean#L110-L124

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_5b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerEquivLocPart
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassFormulaConjugationActionStatement
import Definitions.hex_5c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitSumLocalParts
import Definitions.hex_0e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldedEqOrbitalReps
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.FinTrace

theorem GlobalTheory.FinTrace.card_locPart_conj {G : Type} [Group G] (A B K : Subgroup G) (a g : G) {k : G} (hk : k ∈ K)
    (hAB : ∀ y, y ∈ A ↔ a⁻¹ * y * a ∈ B) :
    Nat.card (GlobalTheory.LKLoc.locPart A K (a * g * k)) = Nat.card (GlobalTheory.LKLoc.locPart B K g) := by sorry
