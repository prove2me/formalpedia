-- Prove2me | solution 1 for Ilic2026.zwF_gt
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T15:19:03.796605+00:00
-- url     : https://prove2.me/submissions/89200566-5b03-4ebb-80a8-36a52ca4a52b

import Definitions.hex_f8.hex_57.Def_Ilic2026_Defs
import Mathlib
open Ilic2026

open SimpleGraph

theorem solution (n : ℕ) (hn : 3 ≤ n) : (n : ℝ) / 4 < zwF n := by
  obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hr : 2 ≤ r := by omega
    unfold zwF
    rw [show 2 * r / 2 = r by omega, show 2 * r % 2 = 0 by omega]
    simp only [zero_ne_one, if_false]
    push_cast
    set R : ℝ := (r : ℝ) with hRdef
    have hR : (2 : ℝ) ≤ R := by rw [hRdef]; exact_mod_cast hr
    have hs2 : Real.sqrt R ^ 2 = R := Real.sq_sqrt (by linarith)
    have hs1 : 1 ≤ Real.sqrt R := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have hsR : Real.sqrt R ≤ R := by nlinarith
    have e1 : (R - 1) * (R - 2) / (2 * R) = R / 2 - 3 / 2 + 1 / R := by field_simp; ring
    have e2 : (R - 1) / R = 1 - 1 / R := by field_simp
    have h1 : (R - 1) / R ≤ (R - 1) / Real.sqrt R :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hsR
    have hinv : 1 / R ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hR
    have ht2 : Real.sqrt ((R - 1) / R) ^ 2 = (R - 1) / R := Real.sq_sqrt (by rw [e2]; linarith)
    have ht0 : 0 ≤ Real.sqrt ((R - 1) / R) := Real.sqrt_nonneg _
    have ht : 1 / 2 < Real.sqrt ((R - 1) / R) := by
      by_contra hc
      push_neg at hc
      nlinarith
    rw [e1]
    linarith
  · have hr : 1 ≤ r := by omega
    unfold zwF
    rw [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]
    simp only [if_true]
    push_cast
    have hR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hs1 : 1 ≤ Real.sqrt (r : ℝ) := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    linarith


