-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.upperDigitSet_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:14:32.749128+00:00
-- url     : https://prove2.me/submissions/b20cfb74-199d-4bd1-b352-0d0e08ef9b29

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    upperDigitSet k ⊆ Set.Icc (diameter k) 1 := by
  rintro x ⟨d, hd, rfl⟩
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkk1_ge : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by linarith
  set r : ℝ := ((k : ℝ) * ((k : ℝ) - 1))⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hkk1_pos.le
  have hr_lt_one : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  have hd_ge2 : ∀ i, (2 : ℝ) ≤ (d i : ℝ) := fun i => by exact_mod_cast (hd i).1
  have hd_le : ∀ i, (d i : ℝ) ≤ (k : ℝ) := fun i => by exact_mod_cast (hd i).2
  have hd_pos : ∀ i, (0 : ℝ) < (d i : ℝ) := fun i => by linarith [hd_ge2 i]
  let a : ℕ → ℝ := fun i => ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹
  let g_up : ℕ → ℝ := fun i => (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i
  let g_lo : ℕ → ℝ := fun i => (k : ℝ)⁻¹ * r ^ i
  have hprod_ge2 : ∀ i, (2 : ℝ) ^ i ≤ ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hdn : (2 : ℝ) ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by nlinarith [hd_ge2 n]
      exact mul_le_mul ih hdn (by norm_num) (le_trans (by positivity) ih)
  have hprod_pos : ∀ i, 0 < ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) :=
    fun i => lt_of_lt_of_le (by positivity) (hprod_ge2 i)
  have hprod_le : ∀ i, ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) ≤ ((k : ℝ) * ((k : ℝ) - 1)) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hdn : (d n : ℝ) * ((d n : ℝ) - 1) ≤ (k : ℝ) * ((k : ℝ) - 1) := by
        have h1 : (d n : ℝ) ≤ (k : ℝ) := hd_le n
        have h2 : (d n : ℝ) - 1 ≤ (k : ℝ) - 1 := by linarith
        exact mul_le_mul h1 h2 (by linarith [hd_ge2 n]) hk_pos.le
      exact mul_le_mul ih hdn (by nlinarith [hd_ge2 n]) (pow_nonneg hkk1_pos.le n)
  have hterm_nonneg : ∀ i, 0 ≤ a i := fun i =>
    inv_nonneg.mpr (mul_pos (hd_pos i) (hprod_pos i)).le
  have hterm_le : ∀ i, a i ≤ g_up i := by
    intro i
    change ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹ ≤ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i
    have hpow_eq : (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = ((2 : ℝ) * (2 : ℝ) ^ i)⁻¹ := by
      rw [mul_inv, inv_pow]
    rw [hpow_eq]
    apply inv_anti₀ (by positivity)
    exact mul_le_mul (hd_ge2 i) (hprod_ge2 i) (by positivity) (hd_pos i).le
  have hterm_ge : ∀ i, g_lo i ≤ a i := by
    intro i
    change (k : ℝ)⁻¹ * r ^ i ≤ ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹
    have hpow_eq : (k : ℝ)⁻¹ * r ^ i = ((k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ^ i)⁻¹ := by
      rw [mul_inv, inv_pow]
    rw [hpow_eq]
    apply inv_anti₀ (mul_pos (hd_pos i) (hprod_pos i))
    exact mul_le_mul (hd_le i) (hprod_le i) (hprod_pos i).le hk_pos.le
  have hg_up_sum : Summable g_up :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (2 : ℝ)⁻¹
  have hg_lo_sum : Summable g_lo :=
    (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (k : ℝ)⁻¹
  have ha_sum : Summable a := Summable.of_nonneg_of_le hterm_nonneg hterm_le hg_up_sum
  refine ⟨?_, ?_⟩
  · have htsum_ge : ∑' i, g_lo i ≤ lurothValue d := hg_lo_sum.tsum_le_tsum hterm_ge ha_sum
    have hgeom_lo : ∑' i, g_lo i = diameter k := by
      change ∑' i, (k : ℝ)⁻¹ * r ^ i = ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
      have hdenom : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := by linarith
      have hkk1_ne : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := hkk1_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
      dsimp [r]
      field_simp
    linarith
  · have htsum_le : lurothValue d ≤ ∑' i, g_up i := ha_sum.tsum_le_tsum hterm_le hg_up_sum
    have hgeom_up : ∑' i, g_up i = 1 := by
      change ∑' i, (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹) ^ i = 1
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    linarith
