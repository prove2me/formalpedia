-- Prove2me | solution 1 for GlobalTheory.LogDerLoc.map_mem_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:51:54.640584+00:00
-- url     : https://prove2.me/submissions/6060c50a-5f37-4beb-8e88-3adb09fcc957

import Mathlib
open Matrix

theorem solution {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (D : Derivation ℤ A A)
    (E : Derivation ℤ B B) (h : ∀ r, E (φ r) = φ (D r)) (J : Ideal A) (hJ : ∀ g ∈ J, D g ∈ J) :
    ∀ x ∈ J.map φ, E x ∈ J.map φ := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, rfl⟩
    rw [h]; exact Ideal.mem_map_of_mem _ (hJ g hg)
  · simp
  · intro a b _ _ ha hb; rw [map_add]; exact add_mem ha hb
  · intro a b hb ihb
    simp only [smul_eq_mul, Derivation.leibniz]
    exact add_mem (Ideal.mul_mem_left (Ideal.map φ J) a ihb) (Ideal.mul_mem_right (E a) (Ideal.map φ J) hb)
