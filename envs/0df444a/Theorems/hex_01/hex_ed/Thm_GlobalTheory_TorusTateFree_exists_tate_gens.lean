-- Prove2me | Theorems.hex_01.hex_ed.Thm_GlobalTheory_TorusTateFree_exists_tate_gens
-- name    : GlobalTheory.TorusTateFree.exists_tate_gens
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:47:59.343111+00:00
-- url     : https://prove2.me/theorems/01edced0-3067-53fa-9086-4385cade4aab
-- title:
--   Torus Tate Free: exists tate gens
-- statement:
--   The Torus Tate Free construction uses the exists tate gens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialLatticeEndomorphismLift.lean#L102-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialLatticeEndomorphismLift.lean#L102-L139

import Mathlib
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_65.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateLatticeSpans
import Definitions.hex_44.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialLatticeEndomorphismLift
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NumberField
open GlobalTheory GlobalTheory.TorusTateFree

theorem GlobalTheory.TorusTateFree.exists_tate_gens : ∀ (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (W : Type) [AddCommGroup W] [Module ℂ W]
    (ρ : 𝓞 E →+* Module.End ℂ W) (M : Type) [CommGroup M] (ex : W → M), (∀ z w, ex (z + w) = ex z * ex w) →
    Function.Surjective ex → ∀ (L : Submodule ℤ W), (∀ z, ex z = 1 ↔ z ∈ L) →
    ∀ (β : 𝓞 E → (M →* M)), (∀ a z, ex (ρ a z) = β a (ex z)) →
    ∀ (α : 𝓞 E →+* Module.End ℤ_[ℓ] (GlobalTheory.HTLat.Tate ℓ M)), (∀ a t n, (α a t).lev n = β a (t.lev n)) →
    ∀ (κ : Type) [Fintype κ] (y : κ → W), (∀ k, y k ∈ L) →
    (∀ x ∈ L, ∃ (c : κ → 𝓞 E) (z : W), z ∈ L ∧ x = ∑ k, ρ (c k) (y k) + (ℓ : ℂ) • z) →
    ∃ T : κ → GlobalTheory.HTLat.Tate ℓ M, ∀ t : GlobalTheory.HTLat.Tate ℓ M, ∃ (c : κ → 𝓞 E) (s : GlobalTheory.HTLat.Tate ℓ M),
      t = ∑ k, α (c k) (T k) + (ℓ : ℤ_[ℓ]) • s := by sorry
