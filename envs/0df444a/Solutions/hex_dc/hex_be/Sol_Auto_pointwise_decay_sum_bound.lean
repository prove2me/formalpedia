-- Prove2me | solution 1 for Auto.pointwise_decay_sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:59:57.591541+00:00
-- url     : https://prove2.me/submissions/1ee18a84-b7cd-474c-8a98-d69076fece52

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{J : ℕ} {d : Fin J → ℝ}
    {C r r0 : ℝ} (hC : 0 ≤ C) (hr0 : 0 < r0) (hr : r0 < r)
    (hd : ∀ i, 0 ≤ d i)
    (hpoint : ∀ i, d i ≤ C * ((i.val + 1 : ℕ) : ℝ) ^ (-1 / r0)) :
    (∑ i, (d i) ^ r) ≤ C ^ r * (r / (r - r0)) := by
  set p : ℝ := r / r0 with hp_def
  have hp : 1 < p := by rw [hp_def, lt_div_iff₀ hr0]; linarith
  have hr' : 0 < r := by linarith
  -- p-series bound
  have pser : ∀ J : ℕ, 1 ≤ J → (∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p)) ≤ r / (r - r0) := by
    intro J hJ
    have hanti : AntitoneOn (fun x : ℝ => x ^ (-p)) (Set.Icc ((1 : ℕ) : ℝ) (J : ℝ)) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := by have := hx.1; push_cast at this; linarith
      exact Real.rpow_le_rpow_of_nonpos hx0 hxy (by linarith)
    have hint := AntitoneOn.sum_le_integral_Ico hJ hanti
    have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
    have hsplit : ∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p) =
        1 + ∑ i ∈ Finset.Ico 1 J, ((i + 1 : ℕ) : ℝ) ^ (-p) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      simp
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
    have hrr : r - r0 ≠ 0 := by linarith
    have : 1 + 1 / (p - 1) = r / (r - r0) := by
      rw [hp_def, show r / r0 - 1 = (r - r0) / r0 by field_simp, one_div_div, eq_div_iff hrr]
      field_simp; ring
    rw [hsplit]; linarith
  -- pointwise bound
  have hpt : ∀ i : Fin J, d i ^ r ≤ C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p) := by
    intro i
    have h1 := Real.rpow_le_rpow (hd i) (hpoint i) hr'.le
    rw [Real.mul_rpow hC (Real.rpow_nonneg (by positivity) _), ← Real.rpow_mul (by positivity)] at h1
    rw [show -1 / r0 * r = -p by rw [hp_def]; ring] at h1
    exact h1
  calc (∑ i, d i ^ r) ≤ ∑ i : Fin J, C ^ r * ((i.val + 1 : ℕ) : ℝ) ^ (-p) := Finset.sum_le_sum (fun i _ => hpt i)
    _ = C ^ r * ∑ i ∈ Finset.range J, ((i + 1 : ℕ) : ℝ) ^ (-p) := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ((i + 1 : ℕ) : ℝ) ^ (-p))]
    _ ≤ C ^ r * (r / (r - r0)) := by
        rcases Nat.eq_zero_or_pos J with hJ | hJ
        · subst hJ; simp; exact mul_nonneg (Real.rpow_nonneg hC _) (div_nonneg hr'.le (by linarith))
        · exact mul_le_mul_of_nonneg_left (pser J hJ) (Real.rpow_nonneg hC _)
