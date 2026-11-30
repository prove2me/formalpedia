-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_38_attachments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:37.515475+00:00
-- url     : https://prove2.me/submissions/e826fd23-ee37-4c5c-a9ed-f525344f1388

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Matrix Complex

theorem solution :
    (∀ z : ℂ, (!![0, z; (starRingEnd ℂ) z, 0])ᵀ * !![(0 : ℂ), 1; 1, 0] =
      !![(starRingEnd ℂ) z, 0; 0, z]) ∧
    (∀ z : ℂ, !![(starRingEnd ℂ) z, 0; 0, z] * !![0, z; (starRingEnd ℂ) z, 0] =
      (z * (starRingEnd ℂ) z) • !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ z w : ℂ, (!![0, z; (starRingEnd ℂ) z, 0])ᵀ * !![(0 : ℂ), 1; 1, 0] *
        !![0, w; (starRingEnd ℂ) w, 0] =
      !![0, (starRingEnd ℂ) z * w; z * (starRingEnd ℂ) w, 0]) ∧
    (∀ z w : ℂ, z ≠ 0 →
      ((starRingEnd ℂ) z * w = z * (starRingEnd ℂ) w ↔ (w / z).im = 0)) ∧
    (∀ z w : ℂ, z ≠ 0 →
      ((∃ l : ℂ, l ≠ 0 ∧ !![0, w; (starRingEnd ℂ) w, 0] = l • !![0, z; (starRingEnd ℂ) z, 0]) ↔
        (w / z).im = 0 ∧ w ≠ 0)) := by
  have key : ∀ z w : ℂ, z ≠ 0 →
      ((starRingEnd ℂ) z * w = z * (starRingEnd ℂ) w ↔ (w / z).im = 0) := by
    intro z w hz
    have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
    rw [← Complex.conj_eq_iff_im, map_div₀]
    constructor
    · intro h; field_simp; linear_combination -h
    · intro h; field_simp at h; linear_combination -h
  refine ⟨?_, ?_, ?_, key, ?_⟩
  · intro z; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro z; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · intro z w; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro z w hz
    constructor
    · rintro ⟨l, hl, h⟩
      have e01 := congrFun (congrFun h 0) 1
      have e10 := congrFun (congrFun h 1) 0
      simp at e01 e10
      refine ⟨?_, by rw [e01]; exact mul_ne_zero hl hz⟩
      rw [← key z w hz, e10, e01]; ring
    · rintro ⟨him, hw⟩
      refine ⟨w / z, div_ne_zero hw hz, ?_⟩
      have hc := (key z w hz).mpr him
      have hcz : (starRingEnd ℂ) z ≠ 0 := by simpa using hz
      ext i j; fin_cases i <;> fin_cases j <;> simp
      · field_simp
      · field_simp; linear_combination -hc
