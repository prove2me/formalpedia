-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.first_descent_of_cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:46.914133+00:00
-- url     : https://prove2.me/submissions/0a6c4f2e-53ec-4b58-9898-f30e18670c3a

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds
import Theorems.hex_70.hex_72.Thm_Formalism_RepresentationBoundsCohomology_N2_cost_bound_kills_obstruction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.RepresentationBoundsCohomology.N2
open Polynomial
private theorem w3_lemma_2 {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
    {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
    (P : GPair G D) {a : A} (b : A) (h : P.Kills a) : P.Kills (b * a) := by
  intro n hn
  rw [mul_smul]
  exact P.N'.smul_mem b (h n hn)
end Formalism.RepresentationBoundsCohomology.N2
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (hB : StatCostBound) : Stat1 := by
  intro ℓ _ hℓ A _ _ G D _ _ _ _ P s H a j hgen hsH hk ha
  by_cases hjs : j ≤ s
  · have hc := cost_bound_kills_obstruction ℓ hℓ A G D P s j hgen hjs hk
    have hb := hB ℓ hℓ j s H hjs hsH
    have hcw : 1 + Real.logb ℓ ((H : ℝ) + 1) ≤ (cW ℓ H : ℝ) := by
      unfold cW
      exact Nat.le_ceil _
    have hlt : (cost ℓ j s : ℝ) < a := by linarith
    have hle : cost ℓ j s ≤ a := by exact_mod_cast hlt.le
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [show (ℓ : A) ^ (cost ℓ j s + e) * G.X ^ j = (ℓ : A) ^ e * ((ℓ : A) ^ cost ℓ j s * G.X ^ j) by ring]
    exact w3_lemma_2 P _ hc
  · push Not at hjs
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hjs
    rw [show (ℓ : A) ^ a * G.X ^ (s + e + 1) = ((ℓ : A) ^ a * G.X ^ (e + 1)) * G.X ^ s by ring]
    exact w3_lemma_2 P _ hk
end Formalism.RepresentationBoundsCohomology.N2
