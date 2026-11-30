-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.mem_UJ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:42:11.721076+00:00
-- url     : https://prove2.me/submissions/ad9252b1-410d-4b48-8043-c78f1e5df956

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_ce.hex_c6.Thm_GlobalTheory_EvenLatIwasawa_hform_eq
import Theorems.hex_dd.hex_10.Thm_GlobalTheory_EvenLatIwasawa_hform_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution {k : GL (Fin n) A} (h : ∀ u v, hform σ J (k.1 *ᵥ u) (k.1 *ᵥ v) = hform σ J u v) : k ∈ UJ σ J := by
  have e : ∀ (X : Matrix (Fin n) (Fin n) A) i j, hform σ X (Pi.single i 1) (Pi.single j 1) = X i j := fun X i j => by
    have : σ ∘ (Pi.single i 1 : Fin n → A) = Pi.single i 1 := funext fun l => by
      by_cases hl : l = i
      · subst hl; simp
      · simp [hl]
    rw [hform_eq, this]; simp
  change cT σ k.1 * J * k.1 = J
  ext i j
  rw [← e (cT σ k.1 * J * k.1), ← hform_mulVec, h, e]
end GlobalTheory.EvenLatIwasawa
