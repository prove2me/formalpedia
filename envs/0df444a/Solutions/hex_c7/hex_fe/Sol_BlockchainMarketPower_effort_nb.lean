-- Prove2me | solution 1 for BlockchainMarketPower.effort_nb
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:51:08.918239+00:00
-- url     : https://prove2.me/submissions/c3258e15-04e6-4147-9f7f-e4cfb0d535e8

import Mathlib
import Definitions.hex_a0.hex_9f.Def_BlockchainMarketPower_Model

open BlockchainMarketPower

theorem enb_profit (n : ℕ) (Ψ e' e : ℝ) :
    supplierProfit .NB n Ψ e' e = Real.sqrt e' * Real.sqrt e ^ (n - 1) * Ψ - e' / 2 := by
  simp only [supplierProfit, noRecallProb, rho]; ring

theorem enb_br (K t : ℝ) (hK : 0 ≤ K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (∀ s ∈ Set.Icc (0 : ℝ) 1, K * s - s ^ 2 / 2 ≤ K * t - t ^ 2 / 2) ↔ t = min K 1 := by
  constructor
  · intro h
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]
      have := h K ⟨hK, hK1⟩
      nlinarith [sq_nonneg (K - t)]
    · rw [min_eq_right hK1]
      have := h 1 ⟨zero_le_one, le_rfl⟩
      by_contra hne
      have : t < 1 := lt_of_le_of_ne ht1 hne
      nlinarith
  · rintro rfl s ⟨hs0, hs1⟩
    rcases le_total K 1 with hK1 | hK1
    · rw [min_eq_left hK1]; nlinarith [sq_nonneg (K - s)]
    · rw [min_eq_right hK1]; nlinarith

theorem enb_sym_iff (n : ℕ) (Ψ e : ℝ) (hΨ : 0 ≤ Ψ) :
    IsSymEffort .NB n Ψ e ↔
      e ∈ Set.Icc (0 : ℝ) 1 ∧ Real.sqrt e = min (Ψ * Real.sqrt e ^ (n - 1)) 1 := by
  unfold IsSymEffort
  simp only [enb_profit]
  constructor
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    refine (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).1 ?_
    intro s ⟨hs0, hs1⟩
    have := h (s ^ 2) ⟨by positivity, by nlinarith⟩
    rw [Real.sqrt_sq hs0] at this
    have hee : Real.sqrt e ^ 2 = e := Real.sq_sqrt he0
    rw [hee]; linarith
  · rintro ⟨⟨he0, he1⟩, h⟩
    refine ⟨⟨he0, he1⟩, ?_⟩
    have hK : 0 ≤ Ψ * Real.sqrt e ^ (n - 1) := by positivity
    have hb := (enb_br _ _ hK (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr he1)).2 h
    intro e' ⟨he'0, he'1⟩
    have := hb (Real.sqrt e') ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr he'1⟩
    rw [Real.sq_sqrt he'0, Real.sq_sqrt he0] at this
    nlinarith

theorem solution (n : ℕ) (hn : 1 ≤ n) (Ψ : ℝ) (hΨ : 0 ≤ Ψ) (e : ℝ) :
    BlockchainMarketPower.IsSymEffort .NB n Ψ e ↔
      (Ψ < 1 ∧ n = 1 ∧ e = Ψ ^ 2) ∨
      (Ψ < 1 ∧ 1 < n ∧ e = 0) ∨
      (1 ≤ Ψ ∧ n = 1 ∧ e = 1) ∨
      (1 < Ψ ∧ n = 2 ∧ (e = 1 ∨ e = 0)) ∨
      (Ψ = 1 ∧ n = 2 ∧ e ∈ Set.Icc (0 : ℝ) 1) ∨
      (1 ≤ Ψ ∧ 2 < n ∧ (e = 1 ∨ e = Ψ ^ (-2 / ((n : ℝ) - 2)) ∨ e = 0)) := by
  rw [enb_sym_iff n Ψ e hΨ]
  constructor
  · rintro ⟨⟨he0, he1⟩, h⟩
    set t := Real.sqrt e with ht
    have het : e = t ^ 2 := (Real.sq_sqrt he0).symm
    have ht0 : 0 ≤ t := Real.sqrt_nonneg _
    have ht1 : t ≤ 1 := Real.sqrt_le_one.mpr he1
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.sub_self, pow_zero, mul_one] at h
      rcases lt_or_ge Ψ 1 with hΨ1 | hΨ1
      · left; refine ⟨hΨ1, rfl, ?_⟩
        rw [min_eq_left hΨ1.le] at h; rw [het, h]
      · right; right; left; refine ⟨hΨ1, rfl, ?_⟩
        rw [min_eq_right hΨ1] at h; rw [het, h]; norm_num
    · -- n ≥ 2
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · -- t = 0
        have he : e = 0 := by rw [het, ← ht0']; norm_num
        rcases lt_or_ge Ψ 1 with hΨ1 | hΨ1
        · right; left; exact ⟨hΨ1, by omega, he⟩
        · rcases Nat.lt_or_ge 2 n with hn3 | hn3
          · right; right; right; right; right; exact ⟨hΨ1, hn3, Or.inr (Or.inr he)⟩
          · have hn2' : n = 2 := by omega
            rcases eq_or_lt_of_le hΨ1 with hΨ1' | hΨ1'
            · right; right; right; right; left
              exact ⟨hΨ1'.symm, hn2', ⟨he0, he1⟩⟩
            · right; right; right; left; exact ⟨hΨ1', hn2', Or.inr he⟩
      rcases eq_or_lt_of_le ht1 with ht1' | ht1'
      · -- t = 1
        have he : e = 1 := by rw [het, ht1']; norm_num
        rw [ht1', one_pow, mul_one] at h
        have hΨ1 : 1 ≤ Ψ := by
          by_contra hc; rw [not_le] at hc
          rw [min_eq_left hc.le] at h; linarith
        rcases Nat.lt_or_ge 2 n with hn3 | hn3
        · right; right; right; right; right; exact ⟨hΨ1, hn3, Or.inl he⟩
        · have hn2' : n = 2 := by omega
          rcases eq_or_lt_of_le hΨ1 with hΨ1' | hΨ1'
          · right; right; right; right; left
            exact ⟨hΨ1'.symm, hn2', ⟨he0, he1⟩⟩
          · right; right; right; left; exact ⟨hΨ1', hn2', Or.inl he⟩
      · -- 0 < t < 1
        have hmin : min (Ψ * t ^ (n - 1)) 1 = Ψ * t ^ (n - 1) := by
          rcases min_choice (Ψ * t ^ (n - 1)) 1 with hc | hc
          · exact hc
          · rw [hc] at h; linarith
        rw [hmin] at h
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        have hk : Ψ * t ^ m = 1 := by
          have : t * (Ψ * t ^ m - 1) = 0 := by
            have e1 : m + 2 - 1 = m + 1 := by omega
            rw [e1, pow_succ] at h; linear_combination -h
          rcases mul_eq_zero.1 this with h0 | h0
          · linarith
          · linarith
        rcases Nat.eq_zero_or_pos m with hm | hm
        · subst hm
          right; right; right; right; left
          simp at hk
          exact ⟨hk, rfl, ⟨he0, he1⟩⟩
        · have htm : t ^ m < 1 := pow_lt_one₀ ht0 ht1' hm.ne'
          have htm0 : 0 < t ^ m := pow_pos ht0' m
          have hΨ1 : 1 < Ψ := by nlinarith
          right; right; right; right; right
          refine ⟨hΨ1.le, by omega, Or.inr (Or.inl ?_)⟩
          have hcast : ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) := by push_cast; ring
          rw [hcast]
          have hΨe : Ψ = ((t ^ (m : ℝ)))⁻¹ := by
            rw [Real.rpow_natCast]; field_simp; linarith
          have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          rw [hΨe, Real.inv_rpow (Real.rpow_nonneg ht0 _), ← Real.rpow_neg (Real.rpow_nonneg ht0 _),
            ← Real.rpow_mul ht0, het]
          have : (m : ℝ) * -(-2 / (m : ℝ)) = ((2 : ℕ) : ℝ) := by field_simp; norm_num
          rw [this, Real.rpow_natCast]
  · intro h
    rcases h with ⟨hΨ1, rfl, rfl⟩ | ⟨hΨ1, hn1, rfl⟩ | ⟨hΨ1, rfl, rfl⟩ | ⟨hΨ1, rfl, rfl | rfl⟩ |
        ⟨rfl, rfl, he⟩ | ⟨hΨ1, hn2, rfl | he | rfl⟩
    · refine ⟨⟨by positivity, by nlinarith⟩, ?_⟩
      rw [Real.sqrt_sq hΨ, Nat.sub_self, pow_zero, mul_one, min_eq_left hΨ1.le]
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.sqrt_zero, zero_pow (by omega), mul_zero, min_eq_left zero_le_one]
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [Real.sqrt_one, one_pow, mul_one, min_eq_right hΨ1]
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [Real.sqrt_one, one_pow, mul_one, min_eq_right hΨ1.le]
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.sqrt_zero, zero_pow (by omega), mul_zero, min_eq_left zero_le_one]
    · refine ⟨he, ?_⟩
      rw [one_mul, pow_one, min_eq_left (Real.sqrt_le_one.mpr he.2)]
    · refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [Real.sqrt_one, one_pow, mul_one, min_eq_right hΨ1]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      have hm : 0 < m := by omega
      have hcast : ((m + 2 : ℕ) : ℝ) - 2 = (m : ℝ) := by push_cast; ring
      rw [hcast] at he
      have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
      have hΨ0 : 0 < Ψ := by linarith
      set t := Ψ ^ (-1 / (m : ℝ)) with ht
      have ht0 : 0 < t := Real.rpow_pos_of_pos hΨ0 _
      have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hΨ1 (by
        apply div_nonpos_of_nonpos_of_nonneg (by norm_num); positivity)
      have het : e = t ^ 2 := by
        rw [he, ht, ← Real.rpow_natCast, ← Real.rpow_mul hΨ0.le]; congr 1; push_cast; ring
      have htm : Ψ * t ^ m = 1 := by
        rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hΨ0.le]
        have : -1 / (m : ℝ) * (m : ℝ) = -1 := by field_simp
        rw [this, Real.rpow_neg_one]; field_simp
      have hsq : Real.sqrt e = t := by rw [het, Real.sqrt_sq ht0.le]
      refine ⟨⟨by rw [het]; positivity, by rw [het]; nlinarith⟩, ?_⟩
      rw [hsq]
      have e1 : m + 2 - 1 = m + 1 := by omega
      rw [e1, pow_succ, ← mul_assoc, htm, one_mul, min_eq_left ht1]
    · refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.sqrt_zero, zero_pow (by omega), mul_zero, min_eq_left zero_le_one]
