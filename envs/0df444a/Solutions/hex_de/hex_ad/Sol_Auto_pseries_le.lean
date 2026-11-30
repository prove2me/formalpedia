-- Prove2me | solution 1 for Auto.pseries_le
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:41:53.967902+00:00
-- url     : https://prove2.me/submissions/ecd57edf-a2a7-4c73-946b-027caff95e54

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{p : ℝ} (hp : 1 < p) (J : ℕ) :
    (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤ p / (p - 1) := by
  rcases Nat.eq_zero_or_pos J with hJ0 | hJ
  · subst hJ0; simp; exact div_nonneg (by linarith) (by linarith)
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc ((1 : ℕ) : ℝ) (J : ℝ)) := by
    intro x hx y hy hxy
    have hx0 : 0 < x := by have := hx.1; push_cast at this; linarith
    exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
  have hint := AntitoneOn.sum_le_integral_Ico hJ hanti
  have hsplit : ∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p) =
      1 + ∑ i ∈ Finset.Ico 1 J, ((i + 1 : ℕ) : ℝ) ^ (-p) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp
  have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hival : ∫ x in ((1 : ℕ) : ℝ)..(J : ℝ), x ^ (-p) = ((J : ℝ) ^ (-p + 1) - 1) / (-p + 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h => by
      rw [Set.mem_uIcc] at h
      rcases h with h | h <;> push_cast at h <;> linarith [h.1, h.2]⟩)]
    push_cast; rw [Real.one_rpow]
  rw [hival] at hint
  have hJp : 0 ≤ (J : ℝ) ^ (-p + 1) := Real.rpow_nonneg (by linarith) _
  have hne1 : (-p + 1) ≠ 0 := by linarith
  have hne2 : (p - 1) ≠ 0 := by linarith
  have hbound : ((J : ℝ) ^ (-p + 1) - 1) / (-p + 1) ≤ 1 / (p - 1) := by
    rw [show ((J : ℝ) ^ (-p + 1) - 1) / (-p + 1) = (1 - (J : ℝ) ^ (-p + 1)) / (p - 1) by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have : 1 + 1 / (p - 1) = p / (p - 1) := by field_simp; ring
  rw [hsplit]; linarith
