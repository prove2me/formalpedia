-- Prove2me | solution 1 for WangRenyiEntropy.Noninteger.noninteger_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:01:53.648249+00:00
-- url     : https://prove2.me/submissions/3fc16bf3-9a71-4bfa-9beb-993d05d26bb4

import Theorems.hex_c9.hex_1f.Thm_WangRenyiEntropy_Noninteger_upper_success_of_mse

open MeasureTheory
open scoped ENNReal
open WangRenyiEntropy.Noninteger

theorem solution (α c : ℝ) (hα : NonintegerOrder α)
    (hc : ApproximationConstant α c) (d : ℕ) (hd : 1 ≤ d)
    (Q : Polynomial ℝ) (hQ : IsBestApproximation α (approximationDegree d) Q)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (n : ℝ)
    (hn : 0 < n) (hbudget : (upperBudget α c d ε : ℝ) ≤ n) :
    ∀ p : Law d,
      (2 / 3 : ℝ≥0∞) ≤ (twoBatchLaw n p)
        {xy | |entropyEstimate α n d Q xy - entropy α p| ≤ ε} := by
  intro p
  have hα0 : 0 < α := hα.1
  have hα1 : α ≠ 1 := by simpa using hα.2 1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL : 0 < logScale d := by
    unfold logScale
    apply Real.log_pos
    have := Real.add_one_le_exp (1 : ℝ)
    nlinarith
  have hCa : 0 < estimatorConstant α c := by
    unfold estimatorConstant
    have hc0 : 0 < c := by linarith [hc.1]
    exact mul_pos hc0 (pow_pos (by unfold taylorDegree; positivity) _)
  set Ca := estimatorConstant α c with hCadef
  set s := min 1 (|1 - α| ^ 2) with hs
  have h1a : 0 < |1 - α| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hα1))
  have hspos : 0 < s := lt_min one_pos (by positivity)
  have hCs : successConstant α c = 24 * Ca ^ 4 / s := rfl
  set Cs := successConstant α c with hCsdef
  have hCspos : 0 < Cs := by rw [hCs]; positivity
  set a := 2 * α with ha
  have hapos : 0 < a := by rw [ha]; linarith
  set M := max 1 (1 / α) with hM
  have hMa : M * a = max 2 a := by
    rw [hM, ha]
    rcases le_total α 1 with h | h
    · have h1 : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      rw [max_eq_right h1, max_eq_left (by linarith)]
      field_simp
    · have h1 : 1 / α ≤ 1 := by rw [div_le_iff₀ hα0]; linarith
      rw [max_eq_left h1, max_eq_right (by linarith)]
      ring
  set X := Cs ^ (1 / a) * (d : ℝ) ^ M / (ε ^ (1 / α) * logScale d) with hX
  set Bt : ℝ := if 1 / 2 < α then rateB α d ε else 0 with hBt
  have hCsa : 0 < Cs ^ (1 / a) := Real.rpow_pos_of_pos hCspos _
  have hdM : 0 < (d : ℝ) ^ M := Real.rpow_pos_of_pos hdpos _
  have hεα : 0 < ε ^ (1 / α) := Real.rpow_pos_of_pos hε _
  have hXnn : 0 ≤ X := by
    rw [hX]; exact div_nonneg (mul_pos hCsa hdM).le (mul_pos hεα hL).le
  have hBtnn : 0 ≤ Bt := by
    rw [hBt]; split_ifs
    · unfold rateB; exact div_nonneg (Real.rpow_nonneg hdpos.le _) (sq_nonneg _)
    · exact le_rfl
  have hE : X + Cs * Bt ≤ n := by
    refine le_trans (Nat.le_ceil _) ?_
    exact hbudget
  have hXn : X ≤ n := by nlinarith
  have hBn : Cs * Bt ≤ n := by nlinarith
  -- term 1
  have hXL : (X * logScale d) ^ a = Cs * (d : ℝ) ^ (max 2 a) / ε ^ 2 := by
    have : X * logScale d = Cs ^ (1 / a) * (d : ℝ) ^ M / ε ^ (1 / α) := by
      rw [hX]; field_simp
    rw [this, Real.div_rpow (mul_pos hCsa hdM).le hεα.le, Real.mul_rpow hCsa.le hdM.le,
      ← Real.rpow_mul hCspos.le, ← Real.rpow_mul hdpos.le, ← Real.rpow_mul hε.le, hMa,
      one_div_mul_cancel hapos.ne', Real.rpow_one]
    congr 1
    have : 1 / α * a = 2 := by rw [ha]; field_simp
    rw [this]; norm_num
  have hT1 : (d : ℝ) ^ (max 2 a) / (n * logScale d) ^ a ≤ ε ^ 2 / Cs := by
    have hle : (X * logScale d) ^ a ≤ (n * logScale d) ^ a :=
      Real.rpow_le_rpow (by positivity) (by gcongr) hapos.le
    have hpos : 0 < (X * logScale d) ^ a := by
      rw [hXL]; exact div_pos (mul_pos hCspos (Real.rpow_pos_of_pos hdpos _)) (by positivity)
    calc (d : ℝ) ^ (max 2 a) / (n * logScale d) ^ a
        ≤ (d : ℝ) ^ (max 2 a) / (X * logScale d) ^ a :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos hdpos _).le hpos hle
      _ = ε ^ 2 / Cs := by
        rw [hXL]
        have : 0 < (d : ℝ) ^ (max 2 a) := by positivity
        field_simp
  have hT2 : (if 1 / 2 < α then (d : ℝ) ^ |1 - 1 / α| / n else 0) ≤ ε ^ 2 / Cs := by
    split_ifs with h
    · have hB : Bt = (d : ℝ) ^ |1 - 1 / α| / ε ^ 2 := by
        rw [hBt, if_pos h]; rfl
      rw [hB] at hBn
      have hDpos : 0 < (d : ℝ) ^ |1 - 1 / α| := by positivity
      rw [div_le_div_iff₀ hn hCspos]
      have : Cs * ((d : ℝ) ^ |1 - 1 / α| / ε ^ 2) * ε ^ 2 = (d : ℝ) ^ |1 - 1 / α| * Cs := by
        field_simp
      nlinarith [sq_nonneg ε]
    · positivity
  have hsmall : Ca ^ 4 *
      (Real.rpow d (max 2 (2 * α)) / Real.rpow (n * logScale d) (2 * α) +
        if 1 / 2 < α then Real.rpow d |1 - 1 / α| / n else 0) ≤
        (1 / 3) * min 1 (|1 - α| ^ 2) * ε ^ 2 / 4 := by
    simp only [Real.rpow_eq_pow]
    rw [← ha, ← hs]
    calc Ca ^ 4 * ((d : ℝ) ^ (max 2 a) / (n * logScale d) ^ a +
          if 1 / 2 < α then (d : ℝ) ^ |1 - 1 / α| / n else 0)
        ≤ Ca ^ 4 * (ε ^ 2 / Cs + ε ^ 2 / Cs) := by gcongr
      _ = 1 / 3 * s * ε ^ 2 / 4 := by
        rw [hCs]; field_simp; ring
  have key := upper_success_of_mse α c hα hc d hd Q hQ ε hε hε1 n (1 / 3) hn (by norm_num)
    hsmall p
  have h23 : ENNReal.ofReal (1 - 1 / 3) = (2 / 3 : ℝ≥0∞) := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  rw [← h23]; exact key
