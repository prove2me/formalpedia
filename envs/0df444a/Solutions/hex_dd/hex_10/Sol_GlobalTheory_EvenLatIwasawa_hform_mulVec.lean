-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.hform_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:09:20.821069+00:00
-- url     : https://prove2.me/submissions/1aab103d-3353-4de8-9974-55a7278ee148

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_ce.hex_c6.Thm_GlobalTheory_EvenLatIwasawa_hform_eq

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
theorem _root_.solution (M : Matrix (Fin n) (Fin n) A) (u v : Fin n → A) :
    hform σ J (M *ᵥ u) (M *ᵥ v) = hform σ (cT σ M * J * M) u v := by
  have : σ ∘ (M *ᵥ u) = M.map σ *ᵥ (σ ∘ u) := funext fun i => RingHom.map_mulVec σ M u i
  rw [hform_eq, hform_eq, this, cT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec (σ ∘ u),
    Matrix.vecMul_transpose]
end GlobalTheory.EvenLatIwasawa
