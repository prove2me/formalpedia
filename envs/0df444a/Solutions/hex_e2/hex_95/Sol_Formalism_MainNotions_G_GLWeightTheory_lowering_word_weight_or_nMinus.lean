-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.lowering_word_weight_or_nMinus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:33:52.521099+00:00
-- url     : https://prove2.me/submissions/bae57afe-e03d-4168-b434-ea8824c8efb0

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) {mu : Fin n → ℤ} {v : V}
    (hv : v ∈ weightSp E mu) {u : Module.End K V} (hu : u ∈ loweringWordMonoid E) :
    (∃ ν, u v ∈ weightSp E ν) ∧ (u v = v ∨ u v ∈ nMinus E) := by
  have hu' : u ∈ Submonoid.closure {F | ∃ a b : Fin n, b < a ∧ F = E a b} := hu
  clear hu
  induction hu' using Submonoid.closure_induction generalizing mu v with
  | mem x hx =>
    obtain ⟨a, b, hab, rfl⟩ := hx
    refine ⟨⟨mu + rootW a b, hs a b mu v hv⟩, Or.inr ?_⟩
    have hle : LinearMap.range (E a b) ≤ nMinus E := by
      unfold nMinus
      exact le_iSup_of_le a (le_iSup_of_le b (le_iSup_of_le hab le_rfl))
    exact hle (LinearMap.mem_range_self _ v)
  | one => exact ⟨⟨mu, hv⟩, Or.inl rfl⟩
  | mul x z _ _ ihx ihz =>
    obtain ⟨⟨ν, hν⟩, h1⟩ := ihz (mu := mu) (v := v) hv
    obtain ⟨⟨ν', hν'⟩, h2⟩ := ihx (mu := ν) (v := z v) hν
    refine ⟨⟨ν', hν'⟩, ?_⟩
    rcases h2 with h2 | h2
    · rcases h1 with h1 | h1
      · left; exact h2.trans h1
      · right
        rw [show (x * z) v = x (z v) from rfl, h2]
        exact h1
    · right; exact h2
end Formalism.MainNotions.G.GLWeightTheory
