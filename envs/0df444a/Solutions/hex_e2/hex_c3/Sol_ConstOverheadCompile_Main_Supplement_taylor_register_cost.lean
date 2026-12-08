-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.taylor_register_cost
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-08T03:36:38.767472+00:00
-- url     : https://prove2.me/submissions/c0f3bb82-e3e8-441a-a639-0f81cea46c1b

import Mathlib
import Definitions.hex_c1.hex_43.Def_ConstOverheadCompile_Main_Supplement_LCU
open ConstOverheadCompile.Main.Supplement
theorem solution : ∀ c : ℝ, 0 < c → ∃ D : ℝ, 0 < D ∧
    ∀ n : ℕ, 1 ≤ n →
      1 ≤ taylorK c n ∧ ((taylorK c n : ℝ) * (kWidth (taylorK c n) : ℝ)) ≤ D * n := by
  intro c hc
  let A := Real.logb 2 (c+2)+1
  have hA : 0 ≤ A := by
    have := Real.logb_nonneg (by norm_num : (1:ℝ)<2) (show 1≤c+2 by linarith)
    dsimp [A]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c*(A+1)+A+2/Real.log 2,by positivity,?_⟩
  intro n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  let L := Real.logb 2 ((n:ℝ)+2)
  have hL : 1 ≤ L := by
    have hh := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
      (show (2:ℝ)≤(n:ℝ)+2 by linarith)
    rw [Real.logb_self_eq_one (by norm_num : (1:ℝ)<2)] at hh
    exact hh
  have hLp : 0 < L := by linarith
  have hpos : 0 < c*(n:ℝ)/L := div_pos (mul_pos hc (by linarith)) hLp
  let K := taylorK c n
  have hK : (K:ℝ) ≤ c*(n:ℝ)/L+1 := (Nat.ceil_lt_add_one hpos.le).le
  have hKpos : 1≤K := Nat.ceil_pos.mpr hpos
  have hmul : c*(n:ℝ)/L ≤ c*n := (div_le_iff₀ hLp).mpr (by simpa using mul_le_mul_of_nonneg_left hL (show 0≤c*(n:ℝ) by positivity))
  have hKn : (K:ℝ)+1 ≤ (c+2)*((n:ℝ)+2) := by nlinarith
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (show (0:ℝ)<(K:ℝ)+1 by positivity) hKn
  rw [Real.logb_mul (by positivity : c+2≠0) (by positivity : (n:ℝ)+2≠0)] at hlog
  have hR : (kWidth K:ℝ) ≤ Real.logb 2 ((K:ℝ)+1)+1 := by
    unfold kWidth
    rw [←Real.natCeil_logb_natCast]
    push_cast
    exact (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith : (1:ℝ)≤(K:ℝ)+1))).le
  have hr : (kWidth K:ℝ) ≤ A+L := by dsimp [A,L] at *; linarith
  have hLupper : L ≤ (2/Real.log 2)*(n:ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ)<(n:ℝ)+2 by positivity)
    unfold L
    rw [Real.logb,div_mul_eq_mul_div]
    apply (div_le_div_iff_of_pos_right hlog2).mpr
    linarith
  have hAdiv : A/L ≤ A := (div_le_iff₀ hLp).mpr (by simpa using mul_le_mul_of_nonneg_left hL hA)
  have hAterm : A ≤ A*(n:ℝ) := by simpa using mul_le_mul_of_nonneg_left hn' hA
  refine ⟨hKpos,?_⟩
  change (K:ℝ)*(kWidth K:ℝ) ≤ _
  calc
    _ ≤ (c*(n:ℝ)/L+1)*(A+L) :=
      mul_le_mul hK hr (by positivity) (by linarith)
    _ = c*(n:ℝ)*(A/L+1)+A+L := by field_simp; ring
    _ ≤ (c*(A+1)+A+2/Real.log 2)*(n:ℝ) := by
      have h := mul_le_mul_of_nonneg_left (show A/L+1≤A+1 by linarith) (show 0≤c*(n:ℝ) by positivity)
      calc
        c*(n:ℝ)*(A/L+1)+A+L ≤ c*(n:ℝ)*(A+1)+A*(n:ℝ)+(2/Real.log 2)*(n:ℝ) := by linarith
        _ = _ := by ring
