-- Prove2me | solution 1 for DraftPoA.corollary_3_4_parameters
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-13T01:08:05.708706+00:00
-- url     : https://prove2.me/submissions/58b3040b-65db-4462-a1b9-84aa51ff0201

import Mathlib

set_option exponentiation.threshold 2000

lemma w14_DraftPoA_corollary_3_4_parameters_exp_lo : (5511 : ℝ) ≤ Real.exp (1077 / 125) := by
  have h1 : Real.exp (1077 / 125) ^ 125 = Real.exp 1 ^ 1077 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : (5511 : ℝ) ^ 125 ≤ Real.exp 1 ^ 1077 := by
    have : (2.7182818283 : ℝ) ^ 1077 ≤ Real.exp 1 ^ 1077 :=
      pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
    refine le_trans ?_ this
    norm_num
  rw [← h1] at h2
  exact le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le h2

lemma w14_DraftPoA_corollary_3_4_parameters_exp_hi : Real.exp (1077 / 125) ≤ (5536 : ℝ) := by
  have h1 : Real.exp (1077 / 125) ^ 125 = Real.exp 1 ^ 1077 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 1077 ≤ (5536 : ℝ) ^ 125 := by
    have : Real.exp 1 ^ 1077 ≤ (2.7182818286 : ℝ) ^ 1077 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    refine le_trans this ?_
    norm_num
  rw [← h1] at h2
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2

lemma w14_DraftPoA_corollary_3_4_parameters_log10 : (23 / 10 : ℝ) ≤ Real.log 10 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h1 : Real.exp (23 / 10) ^ 10 = Real.exp 1 ^ 23 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 ^ 23 ≤ (10 : ℝ) ^ 10 := by
    have : Real.exp 1 ^ 23 ≤ (2.7182818286 : ℝ) ^ 23 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    refine le_trans this ?_
    norm_num
  rw [← h1] at h2
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h2

theorem solution (m : ℕ) (hm : 10 ^ 2407 ≤ m) :
    let l2 := Real.log (Real.log m)
    let l3 := Real.log (Real.log (Real.log m))
    let ρ := Real.log m / l2 ^ 2
    let ε := 1 / l2
    1 ≤ l3 ∧ 4 * l3 ≤ l2 ∧ Real.log ρ = l2 - 2 * l3 ∧ Real.log ((m : ℝ) / ε) = Real.log m + l3 ∧
    1 < ρ ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
    ((⌈Real.logb ρ ((m : ℝ) / ε)⌉₊ : ℝ) + 1 + ρ) / (1 - ε) ≤
      (1 + 13 * l3 / l2) * (Real.log m / l2) + 3 ∧
    2 / (1 - ε) ≤ 4 := by
  have hmR : (10 : ℝ) ^ 2407 ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hmR
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log m := ⟨_, rfl⟩
  have hL1 : (5536 : ℝ) ≤ L := by
    have h1 : Real.log ((10 : ℝ) ^ 2407) ≤ Real.log m := Real.log_le_log (by positivity) hmR
    rw [Real.log_pow] at h1
    have := w14_DraftPoA_corollary_3_4_parameters_log10
    rw [hL]; push_cast at h1; linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log L := ⟨_, rfl⟩
  have hx0 : (1077 / 125 : ℝ) ≤ x := by
    rw [hx, Real.le_log_iff_exp_le hLpos]
    exact le_trans w14_DraftPoA_corollary_3_4_parameters_exp_hi hL1
  have hxpos : 0 < x := by linarith
  have hexp : Real.exp x = L := by rw [hx, Real.exp_log hLpos]
  have hx4 : x ^ 4 ≤ L := by
    rw [← hexp]
    set t := x - 1077 / 125 with ht
    have ht0 : 0 ≤ t := by rw [ht]; linarith
    have e1 : Real.exp x = Real.exp (1077 / 125) * Real.exp (t / 4) ^ 4 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; rw [ht]; push_cast; ring
    have e2 : 1 + t / 4 ≤ Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have e3 : (1 + t / 4) ^ 4 ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ (by positivity) e2 _
    have e4 : x ^ 4 ≤ (1077 / 125 * (1 + t / 4)) ^ 4 := by
      apply pow_le_pow_left₀ hxpos.le
      rw [ht]; nlinarith
    rw [e1]
    calc x ^ 4 ≤ (1077 / 125 * (1 + t / 4)) ^ 4 := e4
      _ = (1077 / 125 : ℝ) ^ 4 * (1 + t / 4) ^ 4 := by ring
      _ ≤ 5511 * (1 + t / 4) ^ 4 := by
          apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ Real.exp (1077 / 125) * Real.exp (t / 4) ^ 4 :=
          mul_le_mul w14_DraftPoA_corollary_3_4_parameters_exp_lo e3 (by positivity) (Real.exp_pos _).le
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log x := ⟨_, rfl⟩
  have hy4 : 4 * y ≤ x := by
    have := Real.log_le_log (by positivity) hx4
    rw [Real.log_pow, ← hx, ← hy] at this
    push_cast at this; linarith
  have hy1 : 1 ≤ y := by
    rw [hy, Real.le_log_iff_exp_le hxpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogρ : Real.log (L / x ^ 2) = x - 2 * y := by
    rw [Real.log_div hLpos.ne' (by positivity), Real.log_pow, ← hx, ← hy]; push_cast; ring
  have hlogm : Real.log ((m : ℝ) / (1 / x)) = L + y := by
    rw [Real.log_div hmpos.ne' (by positivity), Real.log_div one_ne_zero hxpos.ne', ← hL, ← hy]
    simp
  have hρpos : 0 < L / x ^ 2 := by positivity
  have hρ1 : 1 < L / x ^ 2 := by
    rw [← Real.log_pos_iff hρpos.le, hlogρ]; linarith
  have hε : 1 / x ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith
  have hp8 : 1 / x ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hxpos (by norm_num)]; linarith
  have h1ε : 0 < 1 - 1 / x := by linarith
  simp only [← hL, ← hx, ← hy]
  refine ⟨hy1, hy4, hlogρ, hlogm, hρ1, by positivity, hε, ?_, ?_⟩
  · rw [div_le_iff₀ h1ε]
    have hd : 0 < x - 2 * y := by linarith
    have hz : Real.logb (L / x ^ 2) ((m : ℝ) / (1 / x)) = (L + y) / (x - 2 * y) := by
      rw [Real.logb, hlogρ, hlogm]
    have hz0 : 0 ≤ (L + y) / (x - 2 * y) := by positivity
    have hceil := Nat.ceil_lt_add_one (hz ▸ hz0 : 0 ≤ Real.logb (L / x ^ 2) ((m : ℝ) / (1 / x)))
    rw [hz] at hceil ⊢
    have hzb : (L + y) / (x - 2 * y) ≤ (L / x) * (1 + 4 * (y * (1 / x))) + 1 / 2 := by
      rw [div_le_iff₀ hd]
      have : (L / x * (1 + 4 * (y * (1 / x))) + 1 / 2) * (x - 2 * y)
          = L + y + (L * (2 * y * (x - 4 * y)) / x ^ 2 + (x - 4 * y) / 2) := by
        field_simp; ring
      rw [this]
      have : 0 ≤ L * (2 * y * (x - 4 * y)) / x ^ 2 := by
        apply div_nonneg _ (by positivity)
        apply mul_nonneg hLpos.le
        apply mul_nonneg (by linarith); linarith
      linarith
    obtain ⟨a, ha⟩ : ∃ a, a = L / x := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = 1 / x := ⟨_, rfl⟩
    have hρa : L / x ^ 2 = a * p := by rw [ha, hp]; field_simp
    have e13 : 13 * y / x = 13 * (y * p) := by rw [hp]; ring
    rw [hρa, e13, ← ha, ← hp]
    rw [← ha, ← hp] at hzb
    rw [← hp] at hp8
    have hppos : 0 < p := by rw [hp]; positivity
    have hapos : 0 < a := by rw [ha]; positivity
    have hyp : y * p ≤ 1 / 4 := by
      rw [hp, mul_one_div, div_le_iff₀ hxpos]; linarith
    have key : 0 ≤ a * (p * (9 * y - 2 - 13 * (y * p))) := by
      apply mul_nonneg hapos.le
      apply mul_nonneg hppos.le
      nlinarith
    nlinarith
  · rw [div_le_iff₀ h1ε]; linarith
