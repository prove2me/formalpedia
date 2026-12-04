-- Prove2me | solution 1 for ShrinkingUCB.bound_simplified
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T01:22:33.466728+00:00
-- url     : https://prove2.me/submissions/3527c44c-0d05-42c1-81f0-d726a7724a3e

import Definitions.hex_16.hex_cd.Def_ShrinkingUCB_alpha

open ShrinkingUCB

theorem solution {d N : ℕ} (K T : ℕ) (hd : 1 ≤ d) (hK : 1 ≤ K) (hKN : K ≤ N) (hT : 1 ≤ T) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (K : ℝ) + alpha d N T δ * K +
        10 * alpha d N T δ * √((d : ℝ) * K * T * Real.log ((K : ℝ) * T)) =
      K + (√((d : ℝ) * Real.log ((1 + (N : ℝ) + (T : ℝ) * (N : ℝ)) / δ)) + 1) *
        (K + 10 * √((d : ℝ) * K * T * Real.log ((K : ℝ) * T))) ∧
    (K : ℝ) + alpha d N T δ * K +
        10 * alpha d N T δ * √((d : ℝ) * K * T * Real.log ((K : ℝ) * T)) ≤
      20 * (√(Real.log ((1 + (N : ℝ) + (T : ℝ) * (N : ℝ)) / δ)) *
        √(1 + Real.log ((K : ℝ) * T))) * ((K : ℝ) * √(d : ℝ) + (d : ℝ) * √((K : ℝ) * T)) := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hK hKN)
  constructor
  · unfold alpha
    ring
  set L := Real.log ((1 + (N : ℝ) + (T : ℝ) * (N : ℝ)) / δ) with hL
  set M := Real.log ((K : ℝ) * T) with hM
  have hL1 : 1 ≤ L := by
    have h3 : (3 : ℝ) ≤ (1 + (N : ℝ) + (T : ℝ) * (N : ℝ)) / δ := by
      rw [le_div_iff₀ hδ0]
      nlinarith
    have he : Real.exp 1 ≤ (1 + (N : ℝ) + (T : ℝ) * (N : ℝ)) / δ := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hM0 : 0 ≤ M := Real.log_nonneg (by nlinarith)
  have hsL : 1 ≤ √L := Real.one_le_sqrt.mpr hL1
  have hsd : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.mpr hdR
  have hsM : 1 ≤ √(1 + M) := Real.one_le_sqrt.mpr (by linarith)
  have hMM : √M ≤ √(1 + M) := Real.sqrt_le_sqrt (by linarith)
  have hα : alpha d N T δ = √(d : ℝ) * √L + 1 := by
    unfold alpha
    rw [Real.sqrt_mul (by linarith)]
  have hbig : √((d : ℝ) * K * T * M) = √(d : ℝ) * √((K : ℝ) * T) * √M := by
    rw [show (d : ℝ) * K * T * M = (d : ℝ) * ((K : ℝ) * T) * M by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by linarith)]
  have hdd : √(d : ℝ) * √(d : ℝ) = d := Real.mul_self_sqrt (by linarith)
  have hKT : 0 ≤ √((K : ℝ) * T) := Real.sqrt_nonneg _
  have hsM0 : 0 ≤ √M := Real.sqrt_nonneg _
  rw [hα, hbig]
  have hα2 : √(d : ℝ) * √L + 1 ≤ 2 * (√(d : ℝ) * √L) := by nlinarith
  have t1 : (K : ℝ) + (√(d : ℝ) * √L + 1) * K ≤ 3 * (√L * √(1 + M)) * (K * √(d : ℝ)) := by
    have a : (K : ℝ) + (√(d : ℝ) * √L + 1) * K ≤ 3 * (√(d : ℝ) * √L) * K := by nlinarith
    have b : 3 * (√(d : ℝ) * √L) * K ≤ 3 * (√(d : ℝ) * √L) * K * √(1 + M) := by
      have : 0 ≤ 3 * (√(d : ℝ) * √L) * K := by positivity
      nlinarith
    calc _ ≤ _ := a
      _ ≤ _ := b
      _ = _ := by ring
  have t2 : 10 * (√(d : ℝ) * √L + 1) * (√(d : ℝ) * √((K : ℝ) * T) * √M) ≤
      20 * (√L * √(1 + M)) * (d * √((K : ℝ) * T)) := by
    have a : 10 * (√(d : ℝ) * √L + 1) * (√(d : ℝ) * √((K : ℝ) * T) * √M) ≤
        10 * (2 * (√(d : ℝ) * √L)) * (√(d : ℝ) * √((K : ℝ) * T) * √M) := by
      have : 0 ≤ √(d : ℝ) * √((K : ℝ) * T) * √M := by positivity
      nlinarith
    have b : 10 * (2 * (√(d : ℝ) * √L)) * (√(d : ℝ) * √((K : ℝ) * T) * √M) =
        20 * √L * (d * √((K : ℝ) * T)) * √M := by
      have e : 10 * (2 * (√(d : ℝ) * √L)) * (√(d : ℝ) * √((K : ℝ) * T) * √M) =
          20 * √L * ((√(d : ℝ) * √(d : ℝ)) * √((K : ℝ) * T)) * √M := by ring
      rw [e, hdd]
    have c : 20 * √L * (d * √((K : ℝ) * T)) * √M ≤
        20 * √L * (d * √((K : ℝ) * T)) * √(1 + M) :=
      mul_le_mul_of_nonneg_left hMM (by positivity)
    calc _ ≤ _ := a
      _ = _ := b
      _ ≤ _ := c
      _ = _ := by ring
  have t3 : 3 * (√L * √(1 + M)) * (K * √(d : ℝ)) ≤ 20 * (√L * √(1 + M)) * (K * √(d : ℝ)) := by
    have : 0 ≤ (√L * √(1 + M)) * (K * √(d : ℝ)) := by positivity
    nlinarith
  linarith
