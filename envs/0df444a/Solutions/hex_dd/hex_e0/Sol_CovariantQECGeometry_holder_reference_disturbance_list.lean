-- Prove2me | solution 1 for CovariantQECGeometry.holder_reference_disturbance_list
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T04:55:24.992433+00:00
-- url     : https://prove2.me/submissions/e045ed4d-c087-47b0-b836-6249ac4eccd5

import Mathlib
import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
open CovariantQECGeometry

theorem hold_aux (M : Int) : ∀ xs : List (Int × Int), allBoundedFst M xs →
      -(M * sumAbsSnd xs) ≤ sumProd xs ∧ sumProd xs ≤ M * sumAbsSnd xs := by
  intro xs
  induction xs with
  | nil => intro _; simp [sumProd, sumAbsSnd]
  | cons p xs ih =>
    obtain ⟨a, b⟩ := p
    intro h
    simp only [allBoundedFst] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨i1, i2⟩ := ih h3
    have hM : 0 ≤ M := by linarith
    have hb : 0 ≤ intAbs b := by unfold intAbs; split_ifs <;> omega
    have hb1 : b ≤ intAbs b := by unfold intAbs; split_ifs <;> omega
    have hb2 : -b ≤ intAbs b := by unfold intAbs; split_ifs <;> omega
    simp only [sumProd, sumAbsSnd]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hb1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb2), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 hb2), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb1), mul_nonneg (by linarith : (0:Int) ≤ M - a) hb, mul_nonneg (by linarith : (0:Int) ≤ M + a) hb]

theorem solution (M : Int) :
    ∀ xs : List (Int × Int), allBoundedFst M xs →
      -(M * sumAbsSnd xs) ≤ sumProd xs ∧ sumProd xs ≤ M * sumAbsSnd xs := hold_aux M
