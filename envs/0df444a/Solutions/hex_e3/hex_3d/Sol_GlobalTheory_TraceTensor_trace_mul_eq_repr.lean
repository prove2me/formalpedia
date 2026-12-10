-- Prove2me | solution 1 for GlobalTheory.TraceTensor.trace_mul_eq_repr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T13:10:51.555002+00:00
-- url     : https://prove2.me/submissions/b188a2fa-58c2-4f5c-bf3f-3c911b5ea917

import Mathlib
set_option autoImplicit false
open NumberField
variable {E : Type} [Field E] [NumberField E]
theorem solution (σ : E ≃ₐ[ℚ] E) {ι : Type} [Fintype ι] (e : Module.Basis ι ℚ E)
    (ho : ∀ i j, i ≠ j → Algebra.trace ℚ E (σ (e i) * e j) = 0) (y : E) (i : ι) :
    Algebra.trace ℚ E (σ (e i) * y) = e.repr y i * Algebra.trace ℚ E (σ (e i) * e i) := by
  classical
  conv_lhs => rw [← e.sum_repr y]
  rw [Finset.mul_sum, map_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, map_smul, smul_eq_mul]
  · intro j _ hji
    rw [mul_smul_comm, map_smul, ho i j (Ne.symm hji), smul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h
