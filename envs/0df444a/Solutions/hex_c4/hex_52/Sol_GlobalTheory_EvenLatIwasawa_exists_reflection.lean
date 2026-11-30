-- Prove2me | solution 1 for GlobalTheory.EvenLatIwasawa.exists_reflection
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:18.448374+00:00
-- url     : https://prove2.me/submissions/52aaf8b6-459c-4252-aeea-c3b23d70e741

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
import Theorems.hex_ce.hex_c6.Thm_GlobalTheory_EvenLatIwasawa_hform_eq
import Theorems.hex_9b.hex_3d.Thm_GlobalTheory_EvenLatIwasawa_hform_add_right
import Theorems.hex_10.hex_30.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_right
import Theorems.hex_ee.hex_81.Thm_GlobalTheory_EvenLatIwasawa_hform_add_left
import Theorems.hex_d0.hex_f8.Thm_GlobalTheory_EvenLatIwasawa_hform_smul_left
import Theorems.hex_ca.hex_a6.Thm_GlobalTheory_EvenLatIwasawa_hform_swap
import Theorems.hex_ee.hex_71.Thm_GlobalTheory_EvenLatIwasawa_mem_UJ_of
import Theorems.hex_e8.hex_31.Thm_P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8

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
variable {R : Subring A} {L : Submodule R (Fin n → A)}
namespace GlobalTheory.EvenLatIwasawa
theorem _root_.solution (hσ : ∀ a, σ (σ a) = a) (hJ : ∀ i j, σ (J j i) = J i j) (hR : ∀ a ∈ R, σ a ∈ R)
    (hL : ∀ u ∈ L, ∀ v ∈ L, hform σ J u v ∈ R) {u : Fin n → A} (hu : u ∈ L) {c : A} (hc : c ∈ R)
    (h : c + σ c + c * σ c * hform σ J u u = 0) :
    ∃ k ∈ UJ σ J ⊓ stabGL L, ∀ v, k.1 *ᵥ v = v + (c * hform σ J u v) • u := by
  let T : A → Matrix (Fin n) (Fin n) A := fun c => 1 + c • Matrix.vecMulVec u ((σ ∘ u) ᵥ* J)
  have hT : ∀ c v, T c *ᵥ v = v + (c * hform σ J u v) • u := fun c v => by
    simp only [T, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hform_eq,
      Matrix.dotProduct_mulVec]
    funext i; simp; ring
  have hTT : ∀ a b, a + b + a * b * hform σ J u u = 0 → T a * T b = 1 := fun a b hab => by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, hT, hT, Matrix.one_mulVec, hform_add_right, hform_smul_right, add_assoc, ← add_smul]
    have : b * hform σ J u (Pi.single j 1) + a * (hform σ J u (Pi.single j 1) + b * hform σ J u (Pi.single j 1) *
      hform σ J u u) = 0 := by linear_combination hform σ J u (Pi.single j 1) * hab
    rw [this, zero_smul, add_zero]
  have hm : ∀ a ∈ R, ∀ v ∈ L, T a *ᵥ v ∈ L := fun a ha v hv => by
    rw [hT]; exact add_mem hv (smul_mem' (mul_mem ha (hL u hu v hv)) hu)
  have h' : T (σ c) * T c = 1 := hTT _ _ (by linear_combination h)
  refine ⟨⟨T c, T (σ c), hTT _ _ h, h'⟩, ⟨mem_UJ_of fun v w => ?_, fun v => ⟨hm c hc v, fun hv => ?_⟩⟩, hT c⟩
  · change hform σ J (T c *ᵥ v) (T c *ᵥ w) = _
    rw [hT, hT]
    simp only [hform_add_left, hform_add_right, hform_smul_left, hform_smul_right, map_mul, ← hform_swap hσ hJ]
    linear_combination hform σ J v u * hform σ J u w * h
  · have := hm _ (hR c hc) _ hv
    rwa [Matrix.mulVec_mulVec, h', Matrix.one_mulVec] at this
end GlobalTheory.EvenLatIwasawa
