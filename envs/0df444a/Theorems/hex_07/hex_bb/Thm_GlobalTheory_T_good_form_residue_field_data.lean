-- Prove2me | Theorems.hex_07.hex_bb.Thm_GlobalTheory_T_good_form_residue_field_data
-- name    : GlobalTheory.T.good_form_residue_field_data
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:16:55.305496+00:00
-- url     : https://prove2.me/theorems/07bb54d1-3057-5498-9e92-7452906111ff
-- title:
--   T: good form residue field data
-- statement:
--   The T construction uses the good form residue field data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldDataStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GoodFormResidueFieldDataStatement.lean#L7-L8

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldData
import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_92.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodFormResidueFieldDataStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.good_form_residue_field_data : ∀ {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] (S : Subring A) (σ : A →+* A) (H : Matrix n n A) (ϖ : A) (q : ℕ) (τ : Res S ϖ →+* Res S ϖ), GoodRing S σ ϖ q → GoodForm S σ H → (∀ a ∈ S, τ (red S ϖ a) = red S ϖ (σ a)) → ∃ k : Subring (Res S ϖ), ∃ w : Res S ϖ, ∃ H' : Matrix n n (Res S ϖ), (∀ x ∈ k, τ x = x) ∧ w + τ w = 1 ∧ IsUnit (w - τ w) ∧ (∀ x : Res S ϖ, ∃ a ∈ k, ∃ b ∈ k, x = a + b * w) ∧ (∀ x ∈ k, x ≠ 0 → ∃ y ∈ k, x * y = 1) ∧ Nat.card k = q ∧ Formalism.UG.cT τ (H.map (red S ϖ)) = H.map (red S ϖ) ∧ H.map (red S ϖ) * H' = 1 := by sorry
