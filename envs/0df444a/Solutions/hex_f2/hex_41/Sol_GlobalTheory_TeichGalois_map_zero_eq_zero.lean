-- Prove2me | solution 1 for GlobalTheory.TeichGalois.map_zero_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:10:28.976673+00:00
-- url     : https://prove2.me/submissions/c1f3cc94-134b-407f-9fc5-67274a8c0439

import Mathlib
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsRingEquivOfIsTranscendenceBasis
import Definitions.hex_32.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FbarExistsComplexAutCompEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.TeichGalois
variable {g : ℕ} [Fact g.Prime]
theorem solution (t : Formalism.CyclotomicNorms.Fbar g →* ℂ)
    (ht : ∀ x y : Formalism.CyclotomicNorms.Fbar g, x ≠ 0 → y ≠ 0 → t x = t y → x = y) : t 0 = 0 := by
  classical
  have h2 : t 0 * (t 0 - 1) = 0 := by
    rw [mul_sub, mul_one, ← map_mul, mul_zero, sub_self]
  rcases mul_eq_zero.1 h2 with h | h
  · exact h
  · exfalso
    have h1 : t 0 = 1 := sub_eq_zero.1 h
    have hall : ∀ x, t x = 1 := fun x => by
      have : t (x * 0) = t x * t 0 := map_mul t x 0
      rw [mul_zero, h1, mul_one] at this
      exact this.symm
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (Formalism.CyclotomicNorms.Fbar g))
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    exact hy.2 (ht y 1 hy.1 one_ne_zero (by rw [hall, hall]))
