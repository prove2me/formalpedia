-- Prove2me | solution 1 for SubspaceTheorem.algebraic_matrix_finite_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @Shiv__0
-- created : 2026-11-27T11:40:47.526012+00:00
-- url     : https://prove2.me/submissions/11752654-6e81-4b10-96d8-27117aca3fee

import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

set_option autoImplicit false

-- Target: SubspaceTheorem.algebraic_matrix_finite_subalgebra
theorem solution
    (n : ℕ) (E : Type*) [Field E] [Algebra ℚ E]
    (M : Matrix (Fin n) (Fin n) E)
    (hM : ∀ i j, IsAlgebraic ℚ (M i j)) :
    FiniteDimensional ℚ
      (Algebra.adjoin ℚ (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2)) := by
  have hfin : (Set.range fun ij : Fin n × Fin n => M ij.1 ij.2).Finite :=
    Set.finite_range _
  have hint : ∀ x ∈ Set.range (fun ij : Fin n × Fin n => M ij.1 ij.2), IsIntegral ℚ x := by
    rintro x ⟨⟨i, j⟩, rfl⟩
    exact isAlgebraic_iff_isIntegral.mp (hM i j)
  exact Algebra.finite_adjoin_of_finite_of_isIntegral hfin hint
