-- Prove2me | solution 1 for LinMatroidSecretary.Online.eq_5_harmonic_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:59:20.96625+00:00
-- url     : https://prove2.me/submissions/730e0e95-9c72-4977-97f8-760d2ba8de3a

import Mathlib
import Theorems.hex_c0.hex_4a.Thm_LinMatroidSecretary_Online_sel_formula

open LinMatroidSecretary.Online

namespace EQ5Aux

theorem key_ineq (n k : ℝ) (hk : 0 ≤ k) (hn : 0 < n) (he1 : Real.exp 1 * k ≤ n)
    (he2 : n < Real.exp 1 * (k + 1)) :
    n / Real.exp 1 ≤ 1 + k * Real.log (n / (k + 1)) := by
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hk1 : 0 < k + 1 := by linarith
  set x := n / (Real.exp 1 * (k + 1)) with hx
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]; linarith
  have hxge : k ≤ (k + 1) * x := by
    rw [hx]; rw [show (k + 1) * (n / (Real.exp 1 * (k + 1))) = n / Real.exp 1 by field_simp]
    rw [le_div_iff₀ hE]; linarith
  have hlog : Real.log (n / (k + 1)) = 1 + Real.log x := by
    have : x = (n / (k + 1)) / Real.exp 1 := by rw [hx]; field_simp
    rw [this, Real.log_div (show n / (k + 1) ≠ 0 by positivity) (show Real.exp 1 ≠ 0 by positivity), Real.log_exp]; ring
  have hlx := Real.one_sub_inv_le_log_of_pos hxpos
  have hnx : n / Real.exp 1 = (k + 1) * x := by rw [hx]; field_simp
  rw [hnx, hlog]
  have h1 : k * (1 - x⁻¹) ≤ k * Real.log x := mul_le_mul_of_nonneg_left hlx hk
  have hprod : 0 ≤ ((k + 1) * x - k) * (1 - x) := by
    apply mul_nonneg <;> linarith
  have hid : 1 + k + k * (1 - x⁻¹) - (k + 1) * x = (((k + 1) * x - k) * (1 - x)) / x := by
    field_simp; ring
  have : 0 ≤ (((k + 1) * x - k) * (1 - x)) / x := div_nonneg hprod hxpos.le
  linarith

end EQ5Aux

theorem solution (n : ℕ) (hn : 3 ≤ n) (k : ℕ) (hk : k = ⌊(n : ℝ) / Real.exp 1⌋₊) :
    (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) =
        ((k : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) ∧
      (k : ℝ) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) =
        1 + (k : ℝ) * ∑ j ∈ Finset.Ico (k + 1) n, 1 / (j : ℝ) ∧
      1 + (k : ℝ) * (∫ x in ((k : ℝ) + 1)..(n : ℝ), x⁻¹) ≤
        1 + (k : ℝ) * ∑ j ∈ Finset.Ico (k + 1) n, 1 / (j : ℝ) ∧
      (∫ x in ((k : ℝ) + 1)..(n : ℝ), x⁻¹) = Real.log ((n : ℝ) / ((k : ℝ) + 1)) ∧
      (n : ℝ) / Real.exp 1 ≤ 1 + (k : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) + 1)) ∧
      1 / Real.exp 1 ≤ ((k : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) ∧
      (∀ (F : Type*) [Field F] [Fintype F] (d : ℕ) (R : Type*) [Fintype R] [LinearOrder R],
        Fintype.card R = n → ∀ (v : R → Fin d → F) (e : R), e ∈ OPT F v Finset.univ →
          selProb (alg1 (n := n) k) v e =
            (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) ∧
          selProb (alg1 (n := n) k) v e =
            ((k : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ)) := by
  have hE : 0 < Real.exp 1 := Real.exp_pos 1
  have hElt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hEgt : 2 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hfl1 : (k : ℝ) ≤ n / Real.exp 1 := by rw [hk]; exact Nat.floor_le (by positivity)
  have hfl2 : n / Real.exp 1 < (k : ℝ) + 1 := by rw [hk]; exact Nat.lt_floor_add_one _
  have hek1 : Real.exp 1 * k ≤ n := by rw [le_div_iff₀ hE] at hfl1; linarith
  have hek2 : (n : ℝ) < Real.exp 1 * (k + 1) := by rw [div_lt_iff₀ hE] at hfl2; linarith
  have hk1 : 1 ≤ k := by
    rw [hk, Nat.one_le_floor_iff, le_div_iff₀ hE]; linarith
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn2R : (k : ℝ) + 1 ≤ n := by nlinarith
  have hkn2 : k + 1 ≤ n := by exact_mod_cast hkn2R
  have hkn : k < n := by omega
  have hnpos : (0 : ℝ) < n := by linarith
  -- conjunct 1
  have c1 : (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) =
        ((k : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) := by
    have hI : Finset.Icc (k + 1) n = Finset.Ico (k + 1) (n + 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hI, ← Finset.sum_Ico_add' (fun i : ℕ => (k : ℝ) / ((i : ℝ) - 1)) k n 1,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [add_sub_cancel_right]; ring
  -- conjunct 2
  have c2 : (k : ℝ) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) =
        1 + (k : ℝ) * ∑ j ∈ Finset.Ico (k + 1) n, 1 / (j : ℝ) := by
    rw [Finset.sum_eq_sum_Ico_succ_bot hkn, mul_add, mul_one_div_cancel (by positivity)]
  -- conjunct 3
  have c3' : (∫ x in ((k : ℝ) + 1)..(n : ℝ), x⁻¹) ≤ ∑ j ∈ Finset.Ico (k + 1) n, 1 / (j : ℝ) := by
    have h := AntitoneOn.integral_le_sum (x₀ := (k : ℝ) + 1) (a := n - (k + 1)) (f := fun x : ℝ => x⁻¹)
      (by
        intro x hx y hy hxy
        have : 0 < x := by have := hx.1; linarith
        exact inv_anti₀ this hxy)
    have hcast : ((k : ℝ) + 1) + ((n - (k + 1) : ℕ) : ℝ) = n := by
      rw [Nat.cast_sub hkn2]; push_cast; ring
    rw [hcast] at h
    refine h.trans (le_of_eq ?_)
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast; rw [one_div]
  have c3 : 1 + (k : ℝ) * (∫ x in ((k : ℝ) + 1)..(n : ℝ), x⁻¹) ≤
        1 + (k : ℝ) * ∑ j ∈ Finset.Ico (k + 1) n, 1 / (j : ℝ) := by
    have := mul_le_mul_of_nonneg_left c3' (show (0 : ℝ) ≤ k by positivity)
    linarith
  -- conjunct 4
  have c4 : (∫ x in ((k : ℝ) + 1)..(n : ℝ), x⁻¹) = Real.log ((n : ℝ) / ((k : ℝ) + 1)) := by
    apply integral_inv
    rw [Set.uIcc_of_le hkn2R]
    intro h; have := h.1; linarith [show (0 : ℝ) ≤ k by positivity]
  -- conjunct 5
  have c5 : (n : ℝ) / Real.exp 1 ≤ 1 + (k : ℝ) * Real.log ((n : ℝ) / ((k : ℝ) + 1)) :=
    EQ5Aux.key_ineq n k (by positivity) hnpos hek1 hek2
  -- conjunct 6
  have c6 : 1 / Real.exp 1 ≤ ((k : ℝ) / (n : ℝ)) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) := by
    have hmain : (n : ℝ) / Real.exp 1 ≤ (k : ℝ) * ∑ j ∈ Finset.Ico k n, 1 / (j : ℝ) := by
      rw [c2]; rw [← c4] at c5; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hnpos]
    calc 1 / Real.exp 1 * n = n / Real.exp 1 := by ring
      _ ≤ _ := hmain
  refine ⟨c1, c2, c3, c4, c5, c6, ?_⟩
  intro F _ _ d R _ _ hR v e he
  have hs := sel_formula F d n k hk1 hkn hR v e he
  exact ⟨hs, hs.trans c1⟩
