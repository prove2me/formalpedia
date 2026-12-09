-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.lowerDigitSet_subset_Ioc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:11:00.96964+00:00
-- url     : https://prove2.me/submissions/7e911293-bce6-46e6-9d7d-97fd23135a64

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval

open Prove2MeUpperLowerLurothInterval
open scoped BigOperators

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    lowerDigitSet k ⊆ Set.Ioc 0 (diameter k) := by
  rintro x ⟨d, hd, rfl⟩
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
  have hkk1_ge : (2 : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  have hkk1_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by linarith
  set r : ℝ := ((k : ℝ) * ((k : ℝ) - 1))⁻¹
  have hr_nonneg : 0 ≤ r := inv_nonneg.mpr hkk1_pos.le
  have hr_lt_one : r < 1 := by
    rw [inv_lt_one_iff₀]
    right
    linarith
  let a : ℕ → ℝ := fun i => ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹
  let g : ℕ → ℝ := fun i => (k : ℝ)⁻¹ * r ^ i
  have hd_ge : ∀ i, (k : ℝ) ≤ (d i : ℝ) := fun i => by exact_mod_cast (hd i).2
  have hd_pos : ∀ i, (0 : ℝ) < (d i : ℝ) := fun i => lt_of_lt_of_le hk_pos (hd_ge i)
  have hprod_ge : ∀ i, ((k : ℝ) * ((k : ℝ) - 1)) ^ i ≤ ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      have hdn : (k : ℝ) * ((k : ℝ) - 1) ≤ (d n : ℝ) * ((d n : ℝ) - 1) := by
        have h1 : (k : ℝ) ≤ (d n : ℝ) := hd_ge n
        have h2 : (k : ℝ) - 1 ≤ (d n : ℝ) - 1 := by linarith
        exact mul_le_mul h1 h2 (by linarith) (hd_pos n).le
      exact mul_le_mul ih hdn hkk1_pos.le (le_trans (pow_nonneg hkk1_pos.le n) ih)
  have hterm_pos : ∀ i, 0 < a i := by
    intro i
    apply inv_pos.mpr
    apply mul_pos (hd_pos i)
    exact lt_of_lt_of_le (pow_pos hkk1_pos i) (hprod_ge i)
  have hterm_le : ∀ i, a i ≤ g i := by
    intro i
    change ((d i : ℝ) * ∏ j ∈ Finset.range i, (d j : ℝ) * ((d j : ℝ) - 1))⁻¹ ≤ (k : ℝ)⁻¹ * r ^ i
    have hpow_eq : (k : ℝ)⁻¹ * r ^ i = ((k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ^ i)⁻¹ := by
      rw [mul_inv, inv_pow]
    rw [hpow_eq]
    apply inv_anti₀ (mul_pos hk_pos (pow_pos hkk1_pos i))
    exact mul_le_mul (hd_ge i) (hprod_ge i) (pow_nonneg hkk1_pos.le i) (hd_pos i).le
  have hg_sum : Summable g := (summable_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left (k : ℝ)⁻¹
  have ha_sum : Summable a := Summable.of_nonneg_of_le (fun i => (hterm_pos i).le) hterm_le hg_sum
  refine ⟨?_, ?_⟩
  · have h0 : a 0 ≤ lurothValue d := by
      simpa [lurothValue, a] using ha_sum.le_tsum 0 (fun i _ => (hterm_pos i).le)
    exact lt_of_lt_of_le (hterm_pos 0) h0
  · have htsum_le : lurothValue d ≤ ∑' i, g i := ha_sum.tsum_le_tsum hterm_le hg_sum
    have hgeom : ∑' i, g i = diameter k := by
      change ∑' i, (k : ℝ)⁻¹ * r ^ i = ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) - 1) - 1)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt_one]
      have hdenom : (k : ℝ) * ((k : ℝ) - 1) - 1 ≠ 0 := by linarith
      have hkk1_ne : (k : ℝ) * ((k : ℝ) - 1) ≠ 0 := hkk1_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      dsimp [r]
      field_simp
    linarith
