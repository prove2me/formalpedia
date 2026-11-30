-- Prove2me | solution 1 for ReturnMomentRegion.moment_bounds
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:17:40.441737+00:00
-- url     : https://prove2.me/submissions/b26eba9d-fccd-43dd-8e0a-7b1ea00f6f41

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
theorem solution {n : ℕ} (a b : ℝ) (w c : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, a ≤ c i ∧ c i ≤ b)
    (hs : ∑ i, w i = 1) :
    let x := ∑ i, w i * c i
    let y := ∑ i, w i * (c i)^2
    a ≤ x ∧ x ≤ b ∧ x^2 ≤ y ∧ y ≤ (a+b)*x-a*b := by
  dsimp
  have hlo : 0 ≤ ∑ i, w i * (c i - a) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hc i).1)
  have hhi : 0 ≤ ∑ i, w i * (b - c i) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (hc i).2)
  have hvar : 0 ≤ ∑ i, w i * (c i - ∑ j, w j * c j)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  have hchord : 0 ≤ ∑ i, w i * ((c i - a) * (b - c i)) := Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hc i).1) (sub_nonneg.mpr (hc i).2))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hlo hhi
  simp only [show ∀ i : Fin n, w i * (c i - ∑ j, w j * c j) ^ 2 = w i * (c i)^2 - 2 * (w i * c i) * (∑ j, w j * c j) + w i * (∑ j, w j * c j)^2 by intro i; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hvar
  simp only [show ∀ i : Fin n, w i * ((c i - a) * (b - c i)) = (b+a)*(w i*c i) - w i*(c i)^2 - w i*(a*b) by intro i; ring, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hchord
  rw [hs] at hlo hhi hvar hchord
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> nlinarith

