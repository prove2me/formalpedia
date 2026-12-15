-- Prove2me | solution 1 for MayersUSQC.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:19:23.495196+00:00
-- url     : https://prove2.me/submissions/2348a63e-6adf-4afb-b119-bb01f8ab84c9

import Mathlib
import Definitions.hex_b4.hex_be.Def_MayersUSQC_GeneralModel

open scoped Kronecker

open MayersUSQC

theorem solution {Ch Qh Q C dQ : Type*} [Fintype Ch] [Fintype Qh] [Fintype dQ]
    [DecidableEq dQ] [DecidableEq Q] [DecidableEq C] [DecidableEq Ch]
    (M : GeneralModel Ch Qh Q C dQ) (E' : C → Q → Matrix dQ dQ ℂ) (hC2 : M.IsC2 E')
    (c : C) (q : Q) :
    M.povmExt c q = M.projCQ c q ⊗ₖ E' c q := by
  unfold GeneralModel.povmExt GeneralModel.projCQ
  ext ⟨i, a⟩ ⟨j, b⟩ : 1
  rw [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.sum_apply, Finset.sum_mul,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro ch _
  rw [Matrix.sum_apply]
  by_cases hc : M.cv ch q = c
  · have he := hC2 ch q
    rw [hc] at he
    rw [if_pos hc, ← he, Matrix.sum_apply, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro qh _
    by_cases hq : M.qv ch qh = q <;>
      simp [hq, hc, GeneralModel.povmExtHat]
  · rw [if_neg hc]
    apply Finset.sum_eq_zero
    intro qh _
    by_cases hq : M.qv ch qh = q <;> simp [hq, hc]
