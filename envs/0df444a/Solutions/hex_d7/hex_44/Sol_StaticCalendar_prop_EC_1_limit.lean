-- Prove2me | solution 1 for StaticCalendar.prop_EC_1_limit
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:20:14.651381+00:00
-- url     : https://prove2.me/submissions/de7e00f9-1d1e-456c-8fec-4bdf7c76f875

import Mathlib
import Definitions.hex_1a.hex_46.Def_StaticCalendar_deltaAPX

open MeasureTheory
open StaticCalendar
open Filter Topology

/-- `b^f e^{-b} ≤ f^f e^{-f}` for `b ≥ f ≥ 1`. -/
theorem pow_exp_le (f : ℕ) (hf : 1 ≤ f) (b : ℝ) (hb : (f : ℝ) ≤ b) :
    b ^ f * Real.exp (-b) ≤ (f : ℝ) ^ f * Real.exp (-(f : ℝ)) := by
  have hfpos : (0 : ℝ) < f := by exact_mod_cast hf
  set t := (b - f) / f with ht
  have hbt : b = f * (1 + t) := by rw [ht]; field_simp; ring
  have h1 : (1 + t) ^ f ≤ Real.exp (t * f) := by
    rw [Real.exp_mul]
    have : 0 ≤ 1 + t := by
      have : 0 ≤ t := div_nonneg (by linarith) hfpos.le
      linarith
    calc (1 + t) ^ f ≤ (Real.exp t) ^ f :=
          pow_le_pow_left₀ this (by linarith [Real.add_one_le_exp t]) f
      _ = Real.exp t ^ (f : ℝ) := by rw [Real.rpow_natCast]
  have htf : t * f = b - f := by rw [ht]; field_simp
  rw [htf] at h1
  calc b ^ f * Real.exp (-b) = (f : ℝ) ^ f * (1 + t) ^ f * Real.exp (-b) := by
        rw [hbt, mul_pow]
    _ ≤ (f : ℝ) ^ f * Real.exp (b - f) * Real.exp (-b) := by
        gcongr
    _ = (f : ℝ) ^ f * Real.exp (-(f : ℝ)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf

theorem a_le_inv_e (f : ℕ) (hf : 1 ≤ f) :
    (f : ℝ) ^ f * Real.exp (-(f : ℝ)) / (f.factorial : ℝ) ≤ Real.exp (-1) := by
  induction f, hf using Nat.le_induction with
  | base => simp
  | succ f hf ih =>
    refine le_trans ?_ ih
    have h := pow_exp_le f hf ((f + 1 : ℕ) : ℝ) (by push_cast; linarith)
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hfac : (0 : ℝ) < f.factorial := by exact_mod_cast Nat.factorial_pos f
    have hf1 : (0 : ℝ) < ((f + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hfac]
    calc ((f + 1 : ℕ) : ℝ) ^ f * ((f + 1 : ℕ) : ℝ) * Real.exp (-((f + 1 : ℕ) : ℝ)) * f.factorial
        = ((f + 1 : ℕ) : ℝ) * f.factorial * (((f + 1 : ℕ) : ℝ) ^ f * Real.exp (-((f + 1 : ℕ) : ℝ))) := by ring
      _ ≤ ((f + 1 : ℕ) : ℝ) * f.factorial * ((f : ℝ) ^ f * Real.exp (-(f : ℝ))) := by gcongr
      _ = _ := by ring

theorem telescope (b : ℝ) (f : ℕ) :
    ∑ k ∈ Finset.range (f + 1), (b - k) * (b ^ k / k.factorial) = b ^ (f + 1) / f.factorial := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ]
    have hfac : (0 : ℝ) < f.factorial := by exact_mod_cast Nat.factorial_pos f
    push_cast
    field_simp
    ring

theorem binom_rewrite (T : ℕ) (hT : 0 < T) (b : ℝ) (hb : 1 ≤ b) (hfT : ⌊b⌋₊ ≤ T) :
    binomMinExp T (b / T) b = b - ∑ k ∈ Finset.range (⌊b⌋₊ + 1),
      (T.choose k : ℝ) * (b / T) ^ k * (1 - b / T) ^ (T - k) * (b - k) := by
  set p := b / (T : ℝ)
  have hsum : ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) = 1 := by
    have h := add_pow p (1 - p) T
    rw [show p + (1 - p) = 1 by ring, one_pow] at h
    exact (Finset.sum_congr rfl (fun k _ => by ring)).trans h.symm
  have hsub : ∑ k ∈ Finset.range (⌊b⌋₊ + 1),
      (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * (b - k) =
      ∑ k ∈ Finset.range (T + 1), (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * (b - min b k) := by
    apply Finset.sum_subset_zero_on_sdiff
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_range] at hk
      have : b ≤ (k : ℝ) := by
        have := Nat.lt_floor_add_one b
        have : ((⌊b⌋₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : ⌊b⌋₊ + 1 ≤ k)
        push_cast at this; linarith
      rw [min_eq_left this]; ring
    · intro k hk
      simp only [Finset.mem_range] at hk
      have : (k : ℝ) ≤ b := by
        have := Nat.floor_le (show 0 ≤ b by linarith)
        have : (k : ℝ) ≤ ⌊b⌋₊ := by exact_mod_cast (by omega : k ≤ ⌊b⌋₊)
        linarith
      rw [min_eq_right this]
  rw [hsub, binomMinExp, Finset.sum_congr rfl (fun k _ =>
    show (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * (b - min b k) =
      (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * b -
        (T.choose k : ℝ) * p ^ k * (1 - p) ^ (T - k) * min b k by ring),
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]
  ring

theorem solution (b : ℝ) (hb : 1 ≤ b) :
    ∃ L : ℝ, Tendsto (fun T : ℕ => deltaAPX T b) atTop (𝓝 L) ∧
      1 - (⌊b⌋₊ : ℝ) ^ ⌊b⌋₊ * Real.exp (-(⌊b⌋₊ : ℝ)) / (⌊b⌋₊.factorial : ℝ) ≤ L ∧
      1 - Real.exp (-1) ≤ L ∧
      ∀ k : ℕ, b = k → L = 1 - (k : ℝ) ^ k * Real.exp (-(k : ℝ)) / (k.factorial : ℝ) := by
  set f := ⌊b⌋₊ with hfdef
  have hf1 : 1 ≤ f := Nat.le_floor (by simpa using hb)
  have hbpos : 0 < b := by linarith
  have hfb : (f : ℝ) ≤ b := Nat.floor_le hbpos.le
  have hfac : (0 : ℝ) < f.factorial := by exact_mod_cast Nat.factorial_pos f
  refine ⟨1 - b ^ f * Real.exp (-b) / f.factorial, ?_, ?_, ?_, ?_⟩
  · have hr : Tendsto (fun T : ℕ => (T : ℝ) * (b / T)) atTop (𝓝 b) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with T hT
      have : (T : ℝ) ≠ 0 := by positivity
      field_simp
    have hlim : Tendsto (fun T : ℕ => (b - ∑ k ∈ Finset.range (f + 1),
        (T.choose k : ℝ) * (b / T) ^ k * (1 - b / T) ^ (T - k) * (b - k)) / b) atTop
        (𝓝 ((b - ∑ k ∈ Finset.range (f + 1),
          Real.exp (-b) * b ^ k / k.factorial * (b - k)) / b)) := by
      refine ((tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ =>
        (ProbabilityTheory.tendsto_choose_mul_pow_of_tendsto_mul_atTop k hr).mul_const _)).div_const _)
    have hval : (b - ∑ k ∈ Finset.range (f + 1),
          Real.exp (-b) * b ^ k / k.factorial * (b - k)) / b =
        1 - b ^ f * Real.exp (-b) / f.factorial := by
      have : ∑ k ∈ Finset.range (f + 1), Real.exp (-b) * b ^ k / k.factorial * (b - k) =
          Real.exp (-b) * (b ^ (f + 1) / f.factorial) := by
        rw [← telescope, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this]
      field_simp
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (f + 1)] with T hT
    unfold deltaAPX
    rw [binom_rewrite T (by omega) b hb (by omega)]
  · have := pow_exp_le f hf1 b hfb
    have : b ^ f * Real.exp (-b) / f.factorial ≤
        (f : ℝ) ^ f * Real.exp (-(f : ℝ)) / f.factorial := by gcongr
    linarith
  · have := pow_exp_le f hf1 b hfb
    have : b ^ f * Real.exp (-b) / f.factorial ≤
        (f : ℝ) ^ f * Real.exp (-(f : ℝ)) / f.factorial := by gcongr
    have := a_le_inv_e f hf1
    linarith
  · intro k hk
    have : f = k := by rw [hfdef, hk, Nat.floor_natCast]
    rw [this, hk]
