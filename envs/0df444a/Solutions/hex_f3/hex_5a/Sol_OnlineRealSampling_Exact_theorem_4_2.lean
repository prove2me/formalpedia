-- Prove2me | solution 1 for OnlineRealSampling.Exact.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:21:51.289392+00:00
-- url     : https://prove2.me/submissions/335d94af-4d0e-477e-8a23-ff88dd0d073c

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_fe.hex_34.Thm_OnlineRealSampling_Exact_proposition_6_1

open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F14T42

lemma tSched_succ (ε : ℝ) (n : ℕ) : tSched ε (n+1) =
    if ε * (tSched ε n : ℝ) < 0.1 then tSched ε n + 1 else tSched ε n := rfl

lemma tSched_le (ε : ℝ) (n : ℕ) : tSched ε n ≤ n := by
  induction n with
  | zero => simp [tSched]
  | succ n ih => rw [tSched_succ]; split_ifs <;> omega

lemma tSched_mono (ε : ℝ) (n : ℕ) : tSched ε n ≤ tSched ε (n+1) := by
  rw [tSched_succ]; split_ifs <;> omega

lemma tSched_pos (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tSched ε n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; rw [tSched_succ]; simp [tSched]; norm_num
    · exact le_trans (ih h) (tSched_mono ε n)

lemma clog_bounds (j : ℕ) : (1 : ℝ) ≤ Nat.clog 2 (j+2) ∧ ((Nat.clog 2 (j+2) : ℕ) : ℝ) ≤ j + 1 ∧
    lg (j + 2) ≤ Nat.clog 2 (j+2) := by
  refine ⟨?_, ?_, ?_⟩
  · have : 0 < Nat.clog 2 (j+2) := Nat.clog_pos (by norm_num) (by omega)
    exact_mod_cast this
  · have : Nat.clog 2 (j+2) ≤ j + 1 := Nat.clog_le_of_le_pow (by
      have := Nat.lt_two_pow_self (n := j+1); omega)
    exact_mod_cast this
  · have h := Nat.le_pow_clog (b := 2) (by norm_num) (j+2)
    unfold lg
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    rw [Real.rpow_natCast]; exact_mod_cast h

lemma Dval_pos (j : ℕ) (hj : 1 ≤ j) : (0 : ℝ) < Dval j := by
  have := (clog_bounds j).1
  unfold Dval; push_cast
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  positivity

lemma lg_Dval_le (j : ℕ) (hj : 1 ≤ j) : lg (Dval j) ≤ 10 * lg (j + 2) := by
  obtain ⟨h1, h2, -⟩ := clog_bounds j
  have hD : (Dval j : ℝ) ≤ ((j:ℝ) + 2) ^ 10 := by
    unfold Dval; push_cast
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have e1 : (5000 : ℝ) * j * (Nat.clog 2 (j+2) : ℝ) ≤ 5000 * ((j:ℝ)+2)^2 := by
      have : (j : ℝ) * (Nat.clog 2 (j+2) : ℝ) ≤ ((j:ℝ)+2)^2 := by nlinarith
      nlinarith
    have e2 : (5000 : ℝ) ≤ ((j:ℝ)+2)^8 := by
      have : (3:ℝ)^8 ≤ ((j:ℝ)+2)^8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      norm_num at this; linarith
    calc (5000:ℝ) * j * (Nat.clog 2 (j+2) : ℝ) ≤ 5000 * ((j:ℝ)+2)^2 := e1
      _ ≤ ((j:ℝ)+2)^8 * ((j:ℝ)+2)^2 := by gcongr
      _ = ((j:ℝ)+2)^10 := by ring
  unfold lg
  calc Real.logb 2 (Dval j) ≤ Real.logb 2 (((j:ℝ) + 2) ^ 10) :=
        Real.logb_le_logb_of_le (by norm_num) (Dval_pos j hj) hD
    _ = 10 * Real.logb 2 ((j:ℝ)+2) := by
        rw [Real.logb_pow]; push_cast; ring

lemma ratio_le (j : ℕ) (hj : 1 ≤ j) : 48 * (lg (Dval j) / Dval j) ≤ 0.1 / j := by
  obtain ⟨h1, -, h3⟩ := clog_bounds j
  have hDp := Dval_pos j hj
  have hl := lg_Dval_le j hj
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hDe : (Dval j : ℝ) = 5000 * j * (Nat.clog 2 (j+2) : ℝ) := by unfold Dval; push_cast; ring
  have hL : lg (Dval j) ≤ 10 * (Nat.clog 2 (j+2) : ℝ) := by linarith
  generalize lg (Dval j : ℝ) = L at *
  rw [mul_div_assoc', div_le_div_iff₀ hDp hj', hDe]
  have hc0 : (0:ℝ) ≤ (Nat.clog 2 (j+2) : ℝ) := by linarith
  have : 48 * L * j ≤ 480 * (Nat.clog 2 (j+2) : ℝ) * j := by nlinarith
  nlinarith

lemma harm_le (k : ℕ) : (0.1:ℝ) * ∑ j ∈ Finset.Icc 1 k, (1 / (j:ℝ)) ≤ lg (k + 2) := by
  induction k with
  | zero => simp [lg]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), mul_add]
    have hstep : (0.1:ℝ) * (1 / ((k+1 : ℕ) : ℝ)) ≤ lg (((k+1 : ℕ) : ℝ) + 2) - lg ((k:ℝ) + 2) := by
      unfold lg
      rw [← Real.logb_div (by positivity) (by positivity)]
      have hpos : (0:ℝ) < ((k+1:ℕ):ℝ) + 2 := by positivity
      have hx : (0:ℝ) < (((k+1 : ℕ) : ℝ) + 2) / ((k:ℝ) + 2) := by positivity
      have h1 := Real.one_sub_inv_le_log_of_pos hx
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have hl2 : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have e : 1 - ((((k+1 : ℕ) : ℝ) + 2) / ((k:ℝ) + 2))⁻¹ = 1 / ((k:ℝ) + 3) := by
        push_cast; field_simp; ring
      rw [e] at h1
      push_cast at h1 ⊢
      have : (0.1:ℝ) * (1 / ((k:ℝ) + 1)) ≤ 1 / ((k:ℝ) + 3) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hk0 : (0:ℝ) ≤ 1 / ((k:ℝ) + 1) := by positivity
      nlinarith
    push_cast at hstep ⊢
    linarith

/-- Main numeric bound. -/
lemma sum_bound (ε : ℝ) (hε0 : 0 ≤ ε) (n : ℕ) (hn : 1 ≤ n) :
    48 * ∑ i ∈ Finset.Icc 1 n, lg (deltaSched ε i) / deltaSched ε i ≤
      0.1 * ∑ j ∈ Finset.Icc 1 (tSched ε n), (1 / (j:ℝ)) + ε * ((n:ℝ) - tSched ε n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have ht : tSched ε 1 = 1 := by rw [tSched_succ]; simp [tSched]; norm_num
      simp only [zero_add, Finset.Icc_self, Finset.sum_singleton, deltaSched, ht]
      have := ratio_le 1 le_rfl
      push_cast at this ⊢; simp at this ⊢; linarith
    · have ih := ih hpos
      rw [Finset.sum_Icc_succ_top (by omega), mul_add]
      have htp := tSched_pos ε n hpos
      rw [tSched_succ] at *
      unfold deltaSched
      rw [tSched_succ]
      split_ifs with hc
      · have := ratio_le (tSched ε n + 1) (by omega)
        rw [Finset.sum_Icc_succ_top (by omega), mul_add]
        unfold deltaSched at ih
        push_cast at this ⊢
        have e1 : ε * ((n:ℝ) + 1 - ((tSched ε n : ℝ) + 1)) = ε * ((n:ℝ) - tSched ε n) := by ring
        have e2 : (0.1:ℝ) * (1 / ((tSched ε n : ℝ) + 1)) = 0.1 / ((tSched ε n : ℝ) + 1) := by ring
        linarith
      · have := ratio_le (tSched ε n) htp
        have hle : (0.1:ℝ) / tSched ε n ≤ ε := by
          push Not at hc
          have : (0:ℝ) < tSched ε n := by exact_mod_cast htp
          rw [div_le_iff₀ this]; linarith
        unfold deltaSched at ih
        push_cast at ⊢
        have e1 : ε * ((n:ℝ) + 1 - (tSched ε n : ℝ)) = ε * ((n:ℝ) - tSched ε n) + ε := by ring
        linarith

end F14T42

theorem solution (w : ℕ) {Ξ : Type} [MeasurableSpace Ξ] (μ : Measure Ξ)
    [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle) (henv : AdmissibleEnv env) (ε : ℝ)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    Integrable (lossVar w ε env n) (onlineMeasure μ) ∧
      entropyLoss w μ ε env n ≤ ε * n + 11 * lg (n + 2) := by
  obtain ⟨hI, hL⟩ := proposition_6_1 w μ env henv ε hε0 hε1 n hn
  refine ⟨hI, ?_⟩
  have h1 := F14T42.sum_bound ε hε0 n hn
  have htn := F14T42.tSched_pos ε n hn
  have htle := F14T42.tSched_le ε n
  have h2 := F14T42.harm_le (tSched ε n)
  have h3 := F14T42.lg_Dval_le (tSched ε n) htn
  have hmono : lg ((tSched ε n : ℝ) + 2) ≤ lg ((n : ℝ) + 2) := by
    unfold lg
    apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
    have : (tSched ε n : ℝ) ≤ n := by exact_mod_cast htle
    linarith
  have hε : ε * ((n:ℝ) - tSched ε n) ≤ ε * n := by
    have : (0:ℝ) ≤ tSched ε n := by positivity
    nlinarith
  unfold deltaSched at hL
  unfold deltaSched at h1
  linarith
