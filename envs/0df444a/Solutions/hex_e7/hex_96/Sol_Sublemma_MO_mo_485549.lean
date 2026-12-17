-- Prove2me | solution 1 for Sublemma.MO.mo_485549
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:07:10.026023+00:00
-- url     : https://prove2.me/submissions/f6fa28da-c398-41b7-9c73-e2a91809f6d3

import Mathlib
import Definitions.hex_aa.hex_53.Def_Sublemma_Rem_mo_485549

set_option autoImplicit false

open Problem

open Problem
open Filter Topology

private theorem dig_cases (j : ℕ) : dig j = 0 ∨ dig j = 7 := by
  unfold dig
  split <;> simp_all

private def prefix485549 : ℕ → ℕ
  | 0 => 0
  | m + 1 => prefix485549 m * 10 + dig m

private noncomputable def term485549 (m j : ℕ) : ℝ := (dig (j + m) : ℝ) / 10 ^ (j + 1)
private noncomputable def tail485549 (m : ℕ) : ℝ := ∑' j, term485549 m j

private theorem term_bound (m j : ℕ) : term485549 m j ≤ (7 / 10 : ℝ) * (1 / 10) ^ j := by
  have he : (7 : ℝ) / 10 ^ (j + 1) = (7 / 10) * (1 / 10) ^ j := by
    rw [pow_succ, div_pow, one_pow]
    ring
  rcases dig_cases (j + m) with h | h
  · simp only [term485549, h, Nat.cast_zero, zero_div]
    positivity
  · simpa [term485549, h] using he.le

private theorem term_nonneg (m j : ℕ) : 0 ≤ term485549 m j := by
  unfold term485549
  positivity

private theorem term_summable (m : ℕ) : Summable (term485549 m) :=
  Summable.of_nonneg_of_le (term_nonneg m) (term_bound m)
    ((summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 10 : ℝ)) (by norm_num)).mul_left _)

private theorem sum_scaled (m : ℕ) :
    (∑ j ∈ Finset.range m, term485549 0 j) * (10 : ℝ) ^ m = (prefix485549 m : ℝ) := by
  induction m with
  | zero => simp [prefix485549]
  | succ m ih =>
      rw [Finset.sum_range_succ, add_mul]
      rw [show (∑ j ∈ Finset.range m, term485549 0 j) * (10 : ℝ) ^ (m + 1) =
        (prefix485549 m : ℝ) * 10 by rw [pow_succ, ← mul_assoc, ih]]
      rw [term485549, div_mul_cancel₀ _ (by positivity), prefix485549]
      push_cast
      rfl

private theorem x_scaled (m : ℕ) : x * (10 : ℝ) ^ m = (prefix485549 m : ℝ) + tail485549 m := by
  change (∑' j, term485549 0 j) * (10 : ℝ) ^ m = _
  rw [← (term_summable 0).sum_add_tsum_nat_add m, add_mul, sum_scaled, ← tsum_mul_right]
  congr 1
  apply tsum_congr
  intro j
  unfold term485549
  rw [show j + m + 1 = j + 1 + m by omega, pow_add]
  simp only [Nat.add_zero]
  field_simp

private theorem tail_nonneg (m : ℕ) : 0 ≤ tail485549 m := tsum_nonneg (term_nonneg m)

private theorem tail_lt_one (m : ℕ) : tail485549 m < 1 := by
  have hs := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 10 : ℝ)) (by norm_num)).mul_left (7 / 10 : ℝ)
  have h := (term_summable m).tsum_le_tsum (term_bound m) hs
  change tail485549 m ≤ _ at h
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 10 : ℝ)) (by norm_num)] at h
  norm_num at h
  linarith

private theorem digit485549_ne_one (n : ℕ) (hn : 1 ≤ n) (i : ℕ) : digit (10 ^ n) x i ≠ 1 := by
  have hm : 0 < n * (i + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n * (i + 1) ≠ 0)
  have hf : ⌊x * ((10 ^ n : ℕ) : ℝ) ^ (i + 1)⌋ = (prefix485549 (m + 1) : ℤ) := by
    push_cast
    rw [← pow_mul, hm', x_scaled]
    exact Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [tail_nonneg (m+1), tail_lt_one (m+1)])
  intro h
  unfold digit at h
  rw [hf, Int.toNat_natCast] at h
  have hd : 10 ∣ (10 : ℕ) ^ n := dvd_pow_self _ (by omega)
  have hh := congrArg (fun a : ℕ => a % 10) h
  change prefix485549 (m + 1) % 10 ^ n % 10 = 1 at hh
  rw [Nat.mod_mod_of_dvd _ hd, prefix485549, Nat.add_mod] at hh
  rcases dig_cases m with h0 | h7
  · simp [h0] at hh
  · simp [h7] at hh

 theorem solution : ∀ n : ℕ, 1 ≤ n → ¬ IsNormalIn (10 ^ n) x := by
  intro n hn hnormal
  classical
  have hb : 1 < (10 : ℕ) ^ n := Nat.one_lt_pow (by omega) (by decide)
  let w : Fin 1 → ℕ := fun _ => 1
  have ht := hnormal 1 w (fun _ => hb)
  have he (N : ℕ) : (Finset.range N).filter (fun i => ∀ t : Fin 1,
      digit (10 ^ n) x (i + t) = w t) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro i _ hi
    exact digit485549_ne_one n hn i (by simpa [w] using hi 0)
  simp only [he, Finset.card_empty, Nat.cast_zero, zero_div, pow_one] at ht
  have hh := tendsto_nhds_unique ht (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  have hp : (0 : ℝ) < 1 / ((10 ^ n : ℕ) : ℝ) := by positivity
  linarith
