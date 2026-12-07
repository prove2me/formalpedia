-- Prove2me | solution 1 for GlobalTheory.CharInvAtZero.eq_of_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:20:18.416862+00:00
-- url     : https://prove2.me/submissions/4ce7bf8d-a6f8-403a-8679-979c35621c82

import Mathlib
import Definitions.hex_45.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrPApply
import Definitions.hex_f7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslationInvariantFunctionalRestrict
import Definitions.hex_b0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFunctionalDependsOnValueAtZero
import Theorems.hex_2a.hex_47.Thm_GlobalTheory_SchwartzHadamard_eq_of_eqOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CharInvAtZero
namespace GlobalTheory.CharInvAtZero
theorem _root_.solution : ∀ {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (ℓ : SchwartzMap Y ℂ →L[ℂ] ℂ),
    (∀ L : Y →ₗ[ℝ] ℝ, ∀ f g : SchwartzMap Y ℂ, ⇑g = (fun x => GlobalTheory.ArchSch.ech (L x) * f x) → ℓ g = ℓ f) →
    ∀ f g : SchwartzMap Y ℂ, f 0 = g 0 → ℓ f = ℓ g := by
  intro Y _ _ _ ℓ hinv f g h0
  refine GlobalTheory.SchwartzHadamard.eq_of_eqOn (⊥ : Submodule ℝ Y) ℓ (fun L _ => hinv L) f g ?_
  intro p hp
  rw [Submodule.mem_bot] at hp
  subst hp
  exact h0
end GlobalTheory.CharInvAtZero
