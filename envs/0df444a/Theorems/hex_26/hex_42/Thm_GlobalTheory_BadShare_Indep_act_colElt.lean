-- Prove2me | Theorems.hex_26.hex_42.Thm_GlobalTheory_BadShare_Indep_act_colElt
-- name    : GlobalTheory.BadShare.Indep.act_colElt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:42:42.556157+00:00
-- url     : https://prove2.me/theorems/26421bdb-074c-44db-9b14-ad41425ede2e
-- title:
--   Indep: act col Elt
-- statement:
--   The Indep construction uses the act col Elt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L104-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/WhittakerTranslatesCornerLinearIndependent.lean#L104-L151

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}

theorem GlobalTheory.BadShare.Indep.act_colElt {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M) (L : Lev g N)
    (hL : L.sharp = false) (x : M) (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x) (m n : Fin N) (hmn : (n : ℕ) = m + 1)
    (w : Fin N → ZMod g) (hw : ∀ c, n ≤ c → w c = 0) (h : GG g N) (H : RowUp n h) :
    ρ (colElt n w (hw n le_rfl)) (ρ h x) = L.ψ ((L.co m : ZMod g) * ∑ c, (h⁻¹).val m c * w c) • ρ h x := by sorry
