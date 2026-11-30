-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.pf_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:33:31.055145+00:00
-- url     : https://prove2.me/submissions/8ba32f88-e11c-4496-ba6f-8eda016defcd

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_96.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_PfTrunc
import Theorems.hex_f4.hex_21.Thm_Formalism_MainNotions_G_ExtremalProjector_restNil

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] {n : ℕ}
    (E : GLOps n K V) (hE : IsGLRep E) (a b : Fin n) (hab : a ≠ b) (c T T' : ℕ)
    (hT : Module.finrank K V ≤ T) (hT' : Module.finrank K V ≤ T') : pf E a b c T = pf E a b c T' := by
  have hz : ∀ k, Module.finrank K V ≤ k → divPowE E a b k = 0 := by
    intro k hk
    unfold divPowE
    rw [restNil K V n E hE a b hab k hk, smul_zero]
  have hsum : ∀ S : ℕ, Module.finrank K V ≤ S → pf E a b c S = pf E a b c (Module.finrank K V) := by
    intro S hS
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hS
    unfold pf
    rw [show Module.finrank K V + m + 1 = (Module.finrank K V + 1) + m by ring, Finset.sum_range_add]
    have h0 : ∑ x ∈ Finset.range m, ((-1 : K) ^ (Module.finrank K V + 1 + x) /
        ((Nat.choose (c + (Module.finrank K V + 1 + x)) (Module.finrank K V + 1 + x) : ℕ) : K)) •
        (divPowE E b a (Module.finrank K V + 1 + x) * divPowE E a b (Module.finrank K V + 1 + x)) = 0 :=
      Finset.sum_eq_zero (fun x _ => by rw [hz _ (by omega), mul_zero, smul_zero])
    rw [h0, add_zero]
  rw [hsum T hT, hsum T' hT']
end Formalism.MainNotions.G.ExtremalProjector
