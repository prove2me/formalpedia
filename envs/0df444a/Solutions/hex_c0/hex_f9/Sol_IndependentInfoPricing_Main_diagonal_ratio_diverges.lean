-- Prove2me | solution 1 for IndependentInfoPricing.Main.diagonal_ratio_diverges
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:37:49.100633+00:00
-- url     : https://prove2.me/submissions/e05d6c62-510b-4309-8006-bcec17fd3e9e

import Definitions.hex_31.hex_3a.Def_IndependentInfoPricing_Main_Diagonal

open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

open IndependentInfoPricing.Main

variable {k n : ℕ}

private lemma growth (hk : 1 ≤ k) : 1 < growthR k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold growthR; linarith [one_div_pos.mpr hp]

private lemma largeA (hk : 1 ≤ k) : 2 < baseA k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  exact lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9] : 2 < Real.exp 1) (Real.exp_le_exp.mpr hk')

private lemma largeB (hk : 1 ≤ k) : 2 * baseA k < baseB k := by
  have hp : 0 < (k : ℝ) := by exact_mod_cast hk
  have he : baseB k = baseA k * Real.exp 1 := by
    rw [baseB, baseA, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, growthR,
      show (k:ℝ) * (1 + 1/(k:ℝ)) = k+1 by field_simp, Real.exp_add]
  rw [he, mul_comm 2]
  exact mul_lt_mul_of_pos_left (by linarith [Real.exp_one_gt_d9]) (Real.exp_pos _)

private lemma sigma_bounds (hk : 1 ≤ k) : 1/2 ≤ sigma k ∧ sigma k < 1 := by
  have hb : 0 < baseB k - 1 := by linarith [largeA hk, largeB hk]
  rw [sigma, le_div_iff₀ hb, div_lt_one hb]
  constructor <;> linarith [largeA hk, largeB hk]

private lemma omega_ge (hk : 1 ≤ k) {i : ℕ} (hi : i ≤ n) : 1 ≤ omega k n i := by
  have hg := growth hk
  have h : ⌈(i:ℝ)/growthR k⌉ ≤ (n:ℤ) := by
    apply Int.ceil_le.mpr
    rw [Int.cast_natCast]
    exact (div_le_self (Nat.cast_nonneg _) hg.le).trans (by exact_mod_cast hi)
  have he : (⌈(i:ℝ)/growthR k⌉ : ℝ) ≤ (n:ℝ) := by exact_mod_cast h
  unfold omega; linarith

private lemma omega_step (hk : 1 ≤ k) {i : ℕ} (hi : i < n) :
    omega k n i ≤ 2 * omega k n (i+1) := by
  have hg := growth hk
  have h : ((i+1:ℕ):ℝ)/growthR k ≤ (i:ℝ)/growthR k + 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact add_le_add le_rfl (div_le_self zero_le_one hg.le)
  have he := Int.ceil_mono h
  rw [Int.ceil_add_one] at he
  have ht := (Int.cast_le (R := ℝ)).mpr he
  rw [Int.cast_add, Int.cast_one] at ht
  have hpos := omega_ge hk hi (n := n)
  unfold omega at *
  linarith

private lemma diagonal_closed (h : FamilyParameters k n) : diagonalRevenue k n = diagonalClosedForm k n := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.2.1
  have ha : 0 < baseA k := Real.exp_pos _
  have ho (i : ℕ) (hi : i ≤ n) : 0 < omega k n i := by linarith [omega_ge h.1 hi]
  rw [diagonalRevenue, diagonalClosedForm, ← Finset.sum_Ico_add_eq_sum_Icc h.2.1, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).2
    have ho1 := ho i hi'.le
    have ho2 := ho (i+1) hi'
    rw [diagonalPrice, if_pos hi', massX, if_pos hi', survivalX, survivalX, pow_succ]
    field_simp
  · have ho1 := ho n le_rfl
    rw [diagonalPrice, if_neg (lt_irrefl n), massX, if_neg (lt_irrefl n), survivalX]
    field_simp

private lemma series_lower (hk : 4 ≤ k) (hn : k ≤ n) :
    Real.log k / 8 ≤ ∑ i ∈ Finset.Ico 1 n,
      (1 / omega k n i - 1 / (baseA k * omega k n (i+1))) := by
  have hk1 : 1 ≤ k := by omega
  have hn1 : 1 ≤ n := by omega
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have ha4 : 4 ≤ baseA k := by linarith [Real.add_one_le_exp (k:ℝ), show baseA k = Real.exp k from rfl]
  let d (i : ℕ) : ℝ := n - (i:ℝ) + n / (k:ℝ) + 1
  have hd (i : ℕ) (hi : i ≤ n) : 1 ≤ d i := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    unfold d; linarith [div_nonneg hn0.le hk0.le]
  have bound (i : ℕ) (hi : i ≤ n) : omega k n i ≤ d i := by
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hg : 0 < growthR k := by linarith [growth hk1]
    have h : (i:ℝ) - n / (k:ℝ) ≤ (i:ℝ) / growthR k := by
      apply (le_div_iff₀ hg).mpr
      unfold growthR
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hi' hk0.le]
    unfold omega d
    linarith [Int.le_ceil ((i:ℝ)/growthR k)]
  have step (i : ℕ) (hi : i ∈ Finset.Ico 1 n) :
      Real.log (d i) - Real.log (d (i+1)) ≤
        4 * (1 / omega k n i - 1 / (baseA k * omega k n (i+1))) := by
    have hlt := (Finset.mem_Ico.mp hi).2
    have hd1 := hd i hlt.le
    have hd2 := hd (i+1) hlt
    have ho1 := omega_ge hk1 hlt.le
    have ho2 := omega_ge hk1 (n := n) (i := i+1) hlt
    have hd' : d i = d (i+1) + 1 := by simp only [d, Nat.cast_add, Nat.cast_one]; ring
    have hx : 0 < d i := by linarith
    have hy : 0 < d (i+1) := by linarith
    rw [← Real.log_div hx.ne' hy.ne']
    apply le_trans (Real.log_le_sub_one_of_pos (div_pos hx hy))
    have h1 : d i / d (i+1) - 1 ≤ 2 / omega k n i := by
      rw [hd', add_div, div_self hy.ne']
      have h2 : 1/d (i+1) ≤ 2 / omega k n i := by
        rw [div_le_div_iff₀ hy (by linarith)]
        linarith [bound i hlt.le]
      linarith
    have h2 : 1 / (baseA k * omega k n (i+1)) ≤ (1 / omega k n i) / 2 := by
      rw [div_div, one_div_le_one_div (by nlinarith) (by linarith)]
      nlinarith [omega_step hk1 hlt]
    rw [show 2 / omega k n i = 2 * (1 / omega k n i) by ring] at h1
    linarith
  have hlog : Real.log k / 2 ≤ Real.log (d 1) - Real.log (d n) := by
    have h2 : 2 * Real.log 2 ≤ Real.log k := by
      have hb := Real.log_le_log (by norm_num : (0:ℝ)<2^2) (show (2:ℝ)^2 ≤ k by linarith)
      rw [Real.log_pow] at hb
      norm_num at hb; exact hb
    have h1 : 0 < d 1 := by linarith [hd 1 hn1]
    have h2' : 0 < d n := by linarith [hd n le_rfl]
    have he : (k:ℝ)/2 ≤ d 1 / d n := by
      rw [le_div_iff₀ h2']
      simp only [d, Nat.cast_one]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hn' hk0.le]
    have h3 := Real.log_le_log (by positivity) he
    rw [Real.log_div hk0.ne' (by norm_num), Real.log_div h1.ne' h2'.ne'] at h3
    linarith
  have hs := Finset.sum_le_sum step
  rw [← Finset.mul_sum] at hs
  have ht := Finset.sum_Ico_sub (fun i => -Real.log (d i)) hn1
  simp only [neg_sub_neg] at ht
  linarith

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ kmin : ℕ, 2 ≤ kmin ∧
      ∀ k : ℕ, kmin ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        FamilyParameters k n ∧ c * Real.log (Real.log (baseA k)) ≤ diagonalRevenue k n / baseA k := by
  refine ⟨1/16, by norm_num, 4, by norm_num, ?_⟩
  intro k hk
  obtain ⟨N,hN⟩ := exists_nat_ge (1 + (1 + Real.log (baseA k)) / (baseA k - 1))
  refine ⟨max k N, ?_⟩
  intro n hn
  obtain ⟨hnk, hnN⟩ := max_le_iff.mp hn
  have hk1 : 1 ≤ k := by omega
  have h : FamilyParameters k n := ⟨hk1, by omega, hN.trans (by exact_mod_cast hnN)⟩
  refine ⟨h, ?_⟩
  have ha : 0 < baseA k := Real.exp_pos _
  have ho : 0 < omega k n n := by linarith [omega_ge hk1 (n:=n) le_rfl]
  have hl : 0 ≤ Real.log k := Real.log_nonneg (by exact_mod_cast hk1)
  have hs := series_lower hk hnk
  have hb := mul_le_mul (sigma_bounds hk1).1 hs (by positivity) (by linarith [(sigma_bounds hk1).1])
  rw [show Real.log (baseA k) = (k:ℝ) from Real.log_exp _, diagonal_closed h, le_div_iff₀ ha]
  unfold diagonalClosedForm
  linarith [mul_le_mul_of_nonneg_left hb ha.le, div_pos ha ho]
