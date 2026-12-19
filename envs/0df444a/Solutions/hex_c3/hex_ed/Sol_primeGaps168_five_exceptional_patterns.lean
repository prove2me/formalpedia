-- Prove2me | solution 1 for primeGaps168_five_exceptional_patterns
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:17:07.738176+00:00
-- url     : https://prove2.me/submissions/127dab94-4051-4d35-9820-469dac9308e5

import Mathlib
open Finset
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
theorem solution (w : Fin 5 → ℕ) (s : Fin 5 → ℝ)
    (hw : w = ![1,1,1,2,2] ∨ w = ![1,1,1,1,3]) :
    (∑ D ∈ (univ : Finset (Fin 5)).powerset,
      if ∑ i ∈ D, w i ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 4 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,-55,-3204,0,0] : Fin 6 → ℝ) (Fin.ofNat 6 D.card) / 1000
      else 0) =
    (if w 4 = 2 then -15.224 - 2*∑ i, s i else -2.22 + ∑ i, s i) := by
  let P := (univ : Finset (Fin 5)).powerset
  let C (D : Finset (Fin 5)) : ℤ :=
    if ∑ i ∈ D, w i ≤ 3 then (-1)^D.card * 1000
    else if (∑ i ∈ D, w i) = 4 ∧ ∃ i ∈ D, w i = 1 then
      (![0,0,-55,-3204,0,0] : Fin 6 → ℤ) (Fin.ofNat 6 D.card)
    else 0
  let B (i : Fin 5) (D : Finset (Fin 5)) : ℤ :=
    if (∑ j ∈ D, w j) ≤ 3 ∧ i ∈ D then -((-1)^D.card) else 0
  have counts : (∑ D ∈ P, C D) = (if w 4 = 2 then -15224 else -2220) ∧
      ∀ i, (∑ D ∈ P, B i D) = (if w 4 = 2 then -2 else 1) := by
    rcases hw with rfl|rfl <;> decide +revert +kernel
  have pt (D : Finset (Fin 5)) :
      (if ∑ i ∈ D, w i ≤ 3 then (-1:ℝ)^D.card * (1 - ∑ i ∈ D, s i)
      else if (∑ i ∈ D, w i) = 4 ∧ ∃ i ∈ D, w i = 1 then
        (![0,0,-55,-3204,0,0] : Fin 6 → ℝ) (Fin.ofNat 6 D.card) / 1000
      else 0) = (C D:ℝ)/1000 + ∑ i, (B i D:ℝ)*s i := by
    by_cases h : (∑ i ∈ D, w i) ≤ 3
    · have eq : ∑ i, (B i D:ℝ)*s i = -((-1:ℝ)^D.card) * ∑ i ∈ D, s i := by
        simp [B,h,ite_mul,mul_sum]
      rw [eq]
      simp [C,h]
      ring
    · have e (j : Fin 6) : ((![0,0,-55,-3204,0,0] : Fin 6 → ℤ) j : ℝ) =
          (![0,0,-55,-3204,0,0] : Fin 6 → ℝ) j := by fin_cases j <;> norm_num
      simp [C,B,h,e]
      split <;> simp
  simp_rw [pt]
  rw [sum_add_distrib,← sum_div,sum_comm (s := (univ : Finset (Fin 5)).powerset) (t := univ)]
  simp_rw [← sum_mul,← Int.cast_sum]
  change ((∑ D ∈ P, C D : ℤ) : ℝ)/1000 + ∑ i, ((∑ D ∈ P, B i D : ℤ) : ℝ)*s i = _
  simp_rw [counts.1,counts.2,← mul_sum]
  split_ifs <;> norm_num <;> ring
