-- Prove2me | solution 1 for GlobalTheory.KeyFourth.mulVec_period
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:26:45.926001+00:00
-- url     : https://prove2.me/submissions/57300969-ab1f-4170-9578-8fdb238ecf1a

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
set_option autoImplicit false
open scoped Matrix

theorem solution {g : ℕ} {La : Type} [AddCommGroup La]
    (P : La →+ (Fin g → ℂ))
    (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] La)
    (h τ : Matrix (Fin g) (Fin g) ℂ)
    (hn : ∀ i, h *ᵥ P (bas (Pi.single (Sum.inl i) 1)) = Pi.single i 1 ∧
      h *ᵥ P (bas (Pi.single (Sum.inr i) 1)) = τ *ᵥ Pi.single i 1)
    (a : Fin g ⊕ Fin g → ℤ) :
    h *ᵥ P (bas a) = (fun i => (a (Sum.inl i) : ℂ)) +
      τ *ᵥ (fun i => (a (Sum.inr i) : ℂ)) := by
  classical
  have ha : a = ∑ j, a j • Pi.single j (1 : ℤ) := by
    ext j
    cases j <;> simp [Pi.single_apply]
  conv_lhs => rw [ha]
  simp only [map_add, map_sum, map_zsmul, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Fintype.sum_sum_type]
  simp only [(hn _).1, (hn _).2]
  simp_rw [← Matrix.mulVec_smul]
  rw [← Matrix.mulVec_sum]
  congr 1
  · ext j
    simp [Pi.single_apply]
  · congr 1
    ext j
    simp [Pi.single_apply]
