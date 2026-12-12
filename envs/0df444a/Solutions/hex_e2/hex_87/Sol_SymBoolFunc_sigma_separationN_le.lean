-- Prove2me | solution 1 for SymBoolFunc.sigma_separationN_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:00.095613+00:00
-- url     : https://prove2.me/submissions/617abf39-b77a-4557-9a7c-c4436b8e96a3

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights

section

namespace SymBoolFunc

open Filter

theorem ellOf_gt_one (n : ℕ) : 1 < ellOf n := by
  rw [ellOf, Real.lt_log_iff_exp_lt (by positivity)]
  have := Real.exp_one_lt_d9
  have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- `σ N ≤ 6K + 32ℓ + σ` for the completion degree with `H = e^ℓ`, `B ≤ n`, `ℓ = log(n+3)`. -/
theorem sigma_separationN_le__sol {K B n : ℕ} {σ : ℝ} (hσ : 0 < σ) (hBn : B ≤ n) :
    σ * separationN K B (Real.exp (ellOf n)) σ ≤ 6 * K + 32 * ellOf n + σ := by
  have hℓ1 := ellOf_gt_one n
  set T' := 4 * K * Real.log 4 + 2 * Real.log (2 * B) + 4 * Real.log (12 * Real.exp (ellOf n)) + 12
  have hceil : (separationN K B (Real.exp (ellOf n)) σ : ℝ) ≤ T' / σ + 1 := by
    have := Nat.ceil_lt_add_one (a := T' / σ) (by
      have hB : 0 ≤ Real.log (2 * B) := by
        rcases Nat.eq_zero_or_pos B with h | h
        · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]
        · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast h
          exact Real.log_nonneg (by linarith)
      have h12 : 0 ≤ Real.log (12 * Real.exp (ellOf n)) := Real.log_nonneg (by
        have := Real.one_le_exp (show 0 ≤ ellOf n by linarith); nlinarith)
      have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      positivity)
    exact this.le
  have hlog4 : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hlog2B : Real.log (2 * B) ≤ 1 + ellOf n := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h, Nat.cast_zero, mul_zero, Real.log_zero]; linarith
    · have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast h
      have hBn' : (B : ℝ) ≤ n := by exact_mod_cast hBn
      rw [Real.log_mul (by norm_num) (by linarith)]
      have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h3 : Real.log B ≤ ellOf n := by
        rw [ellOf]; exact Real.log_le_log (by linarith) (by linarith)
      linarith
  have hlog12 : Real.log (12 * Real.exp (ellOf n)) ≤ 3 + ellOf n := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    have : Real.log 12 < 3 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.7 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h4 := pow_lt_pow_left₀ he (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
      rw [h3]; norm_num at h4; linarith
    linarith
  have hK0 := Nat.cast_nonneg (α := ℝ) K
  have hT' : T' ≤ 6 * K + 32 * ellOf n := by
    simp only [T']; nlinarith
  calc σ * separationN K B (Real.exp (ellOf n)) σ ≤ σ * (T' / σ + 1) :=
        mul_le_mul_of_nonneg_left hceil hσ.le
    _ = T' + σ := by field_simp
    _ ≤ _ := by linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.sigma_separationN_le__sol := @SymBoolFunc.sigma_separationN_le__sol
