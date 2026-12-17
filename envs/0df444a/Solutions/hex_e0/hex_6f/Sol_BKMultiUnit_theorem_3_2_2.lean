-- Prove2me | solution 2 for BKMultiUnit.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:44:23.486494+00:00
-- url     : https://prove2.me/submissions/7f4c9051-551b-4c88-811c-e735897d1824

import Theorems.hex_20.hex_5b.Thm_BKMultiUnit_proposition_3_1
import Theorems.hex_95.hex_96.Thm_BKMultiUnit_balanced_truncExp_opt
import Theorems.hex_a4.hex_12.Thm_BKMultiUnit_truncExp_e_vcg_log_bound
import Theorems.hex_b2.hex_e5.Thm_BKMultiUnit_small_market_truncExp_bound
import Theorems.hex_19.hex_5c.Thm_BKMultiUnit_uniform_large_truncExp_bound

open BKMultiUnit Set MeasureTheory
open scoped ENNReal

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal ((Real.exp (1 / Real.exp 1) - 1) * n) ≤
        ((compComplexity n n (lambdaRegClass 0) 1 : ℕ∞) : ℝ≥0∞) ∧
      compComplexity n n (lambdaRegClass 0) 1 ≤
        ((⌈(Real.exp (1 / Real.exp 1) - 1) * n + 1.05 * Real.log n⌉₊ : ℕ) : ℕ∞) := by
  rw [proposition_3_1]
  have he : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  constructor
  · let z := (Real.exp (1 / Real.exp 1) - 1) * n
    have bound : (⌈z⌉₊ : ℕ∞) ≤ compComplexity n n texpClass 1 := by
      refine le_iInf fun k => le_iInf fun hk => ?_
      have h := hk (truncExp (Real.exp 1)) ⟨_,⟨he,le_rfl⟩,rfl⟩
      rw [ENNReal.ofReal_one,one_mul,balanced_truncExp_opt n _ ⟨he,le_rfl⟩] at h
      have H := h.trans (truncExp_e_vcg_log_bound n k hn)
      have hlog : 0 ≤ Real.log (((n+k : ℕ) : ℝ) / n) :=
        Real.log_nonneg ((one_le_div hn').mpr (by simp))
      have HH := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
      rw [ENNReal.toReal_ofReal (by positivity)] at HH
      simp only [ENNReal.toReal_natCast] at HH
      have hlog' : 1 / Real.exp 1 ≤ Real.log (((n+k : ℕ) : ℝ) / n) := by
        apply (div_le_iff₀ (Real.exp_pos 1)).mpr
        apply (le_of_mul_le_mul_left _ hn')
        nlinarith only [HH]
      have hpos : 0 < ((n+k : ℕ) : ℝ) / n := by positivity
      have hb := (Real.exp_le_exp.mpr hlog').trans_eq (Real.exp_log hpos)
      have hp := (le_div_iff₀ hn').mp hb
      push_cast at hp
      exact_mod_cast Nat.ceil_le.mpr (show z ≤ k by dsimp [z]; linarith)
    calc
      _ ≤ ENNReal.ofReal (⌈z⌉₊ : ℝ) := ENNReal.ofReal_le_ofReal (Nat.le_ceil z)
      _ = ((⌈z⌉₊ : ℕ∞) : ℝ≥0∞) := by simp
      _ ≤ _ := ENat.toENNReal_mono bound
  · change compComplexity n n texpClass 1 ≤ (tn n : ℕ∞)
    refine iInf₂_le (tn n) ?_
    rintro μ ⟨r,hr,rfl⟩
    rw [ENNReal.ofReal_one,one_mul,balanced_truncExp_opt n r hr]
    by_cases hbig : 100 ≤ n
    · exact uniform_large_truncExp_bound n hbig r hr
    · exact small_market_truncExp_bound n hn (by omega) r hr
