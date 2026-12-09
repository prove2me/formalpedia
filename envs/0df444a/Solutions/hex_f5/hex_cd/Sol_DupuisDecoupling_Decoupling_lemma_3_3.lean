-- Prove2me | solution 1 for DupuisDecoupling.Decoupling.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:22:29.495473+00:00
-- url     : https://prove2.me/submissions/4735e363-7f5d-4e10-9403-b15b80777e14

import Mathlib
import Definitions.hex_3f.hex_33.Def_DupuisDecoupling_Decoupling_Entropies
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

open Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder Kronecker ENNReal

set_option autoImplicit false

theorem solution {A : Type} [Fintype A] [DecidableEq A] (M N : Matrix A A ℂ) :
    (M * N).trace = ((M ⊗ₖ N) * DupuisDecoupling.Decoupling.swapOp A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    DupuisDecoupling.Decoupling.swapOp, Matrix.of_apply, Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · simp
