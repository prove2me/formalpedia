-- Prove2me | Theorems.hex_35.hex_c1.Thm_GlobalTheory_ModularLattice_HasModular_one
-- name    : GlobalTheory.ModularLattice.HasModular.one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:05:59.841033+00:00
-- url     : https://prove2.me/theorems/35c16b81-3852-4fee-9ac5-1e82776483cd
-- title:
--   Has Modular: one
-- statement:
--   The Has Modular construction uses the one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L531-L580
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L531-L580

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {E : Type} [Field E] [NumberField E]
variable {d : ℕ}
variable {σ : E →+* E} {h : (Fin d → E) → (Fin d → E) → E}

theorem GlobalTheory.ModularLattice.HasModular.one (hσ : ∀ x, σ (σ x) = x) (hadd : ∀ y x x', h y (x + x') = h y x + h y x')
    (hsm : ∀ y (a : E) x, h y (a • x) = a * h y x) (hsy : ∀ x y, h y x = σ (h x y)) (hd : Even d)
    (hun : ∀ p : Ideal (𝓞 E), p.IsMaximal → ∃ θ, conjO σ θ - θ ∉ p) {A : FractionalIdeal (𝓞 E)⁰ E} (hA0 : A ≠ 0)
    (hAσ : ∀ z ∈ A, σ z ∈ A) (hA : HasModular h A) : HasModular h 1 := by sorry
