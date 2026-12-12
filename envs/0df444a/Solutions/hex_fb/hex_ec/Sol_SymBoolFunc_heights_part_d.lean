-- Prove2me | solution 1 for SymBoolFunc.heights_part_d
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:00.651264+00:00
-- url     : https://prove2.me/submissions/53f6bf10-826e-4bd6-b90d-d02eeef55037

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

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

/-- `(1 - κ)/(1 + κ) ≤ e^{-2κ}` and `(1 + κ)/(1 - κ) ≤ e^{2.01κ}` for `0 < κ ≤ 1/128`. -/
theorem kappa_ratio_bounds {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 128) :
    (1 - κ) / (1 + κ) ≤ Real.exp (-2 * κ) ∧ (1 + κ) / (1 - κ) ≤ Real.exp (2.01 * κ) := by
  constructor
  · have hb := Real.exp_bound (x := -2 * κ) (by rw [abs_le]; constructor <;> linarith)
      (n := 3) (by norm_num)
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, pow_zero, pow_one] at hb
    norm_num at hb
    rw [abs_of_pos hκ] at hb
    have hlow : 1 - 2 * κ + 2 * κ ^ 2 - 16 / 9 * κ ^ 3 ≤ Real.exp (-2 * κ) := by
      have := (abs_le.mp hb).1
      rw [show (-2 * κ) = -(2 * κ) by ring]
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hκ 3, pow_pos hκ 4]
  · have h1 := Real.quadratic_le_exp_of_nonneg (x := 2.01 * κ) (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos hκ 2, pow_pos hκ 3]

/-- `1/(1 - e^{-3κ/2}) ≤ 1/κ` for `0 < κ ≤ 1/128`. -/
theorem one_sub_exp_ge_kappa {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 128) :
    κ ≤ 1 - Real.exp (-(3 / 2) * κ) := by
  have hb := Real.exp_bound (x := -(3 / 2) * κ) (by rw [abs_le]; constructor <;> linarith)
    (n := 2) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, pow_zero, pow_one] at hb
  norm_num at hb
  rw [abs_of_pos hκ] at hb
  have := (abs_le.mp hb).2
  rw [show -(3 / 2) * κ = -(3 / 2 * κ) by ring]
  nlinarith

/-- A geometric sum with ratio `e^{-3κ/2}` is at most `1/κ`. -/
theorem geom_sum_exp_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 128) (m : ℕ) :
    ∑ s ∈ range m, Real.exp (-(3 / 2) * κ) ^ s ≤ 1 / κ := by
  have hr : Real.exp (-(3 / 2) * κ) < 1 := Real.exp_lt_one_iff.mpr (by linarith) |>.trans_le' le_rfl
  have hk := one_sub_exp_ge_kappa hκ hκ1
  rw [geom_sum_eq hr.ne m]
  have h0 : 0 ≤ Real.exp (-(3 / 2) * κ) ^ m := by positivity
  have h1 : Real.exp (-(3 / 2) * κ) ^ m ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hr.le
  set r := Real.exp (-(3 / 2) * κ)
  have e : (r ^ m - 1) / (r - 1) = (1 - r ^ m) / (1 - r) := by
    rw [← neg_sub (r ^ m), ← neg_sub r, neg_div_neg_eq]
  rw [e, div_le_div_iff₀ (by linarith) hκ]
  nlinarith

theorem qt_eq {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} (W : WorkingBlock C) :
    W.qt = (1 - W.kappa) / (1 + W.kappa) := by
  have hn : (0 : ℝ) < n := by have := W.two_t_lt; exact_mod_cast (by omega : 0 < n)
  have hu : (W.u : ℝ) = n - 2 * W.t := by
    have h := W.two_t_lt
    have : ((n - 2 * W.t : ℕ) : ℝ) = (n : ℝ) - 2 * W.t := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    exact this
  have hnt : (n : ℝ) - W.t ≠ 0 := by
    have := W.two_t_lt
    have : (W.t : ℝ) < n := by exact_mod_cast (by omega : W.t < n)
    linarith
  have h2 : (n : ℝ) + (n - 2 * W.t) ≠ 0 := by
    have : (W.t : ℝ) < n := by have := W.two_t_lt; exact_mod_cast (by omega : W.t < n)
    linarith
  rw [WorkingBlock.qt, WorkingBlock.kappa, hu, eq_div_iff (by
    rw [one_add_div hn.ne']; exact div_ne_zero h2 hn.ne'), div_mul_eq_mul_div,
    div_eq_iff hnt]
  field_simp
  ring

/-- Part (d) of Proposition `prop:filtered-defect-heights` from the envelopes (c). -/
theorem heights_part_d__sol {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}
    {W : WorkingBlock C} (E : ℤ → ℂ) (H₀ : ℝ) (hκ0 : 0 < W.kappa) (hκ1 : W.kappa ≤ 1 / 128)
    (hc1 : ∀ s : ℕ, 1 ≤ s → s < W.u →
      ‖E ((n : ℤ) - W.t - s)‖ ≤ Real.exp (H₀ - 64 * W.kappa * s))
    (hc2 : ∀ s : ℕ, s ≤ W.t → ‖E ((W.t : ℤ) - s)‖ ≤ Real.exp (H₀ + W.kappa * s / 2) ∧
      ‖E ((n : ℤ) - W.t + s)‖ ≤ Real.exp (H₀ + W.kappa * s / 2)) :
    ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa ∧
      W.qt ≤ Real.exp (-2 * W.kappa) ∧ W.qt⁻¹ ≤ Real.exp (2.01 * W.kappa) := by
  set κ := W.kappa with hκ
  have h2t := W.two_t_lt
  have hu : W.u = n - 2 * W.t := rfl
  obtain ⟨hq1, hq2⟩ := kappa_ratio_bounds hκ0 hκ1
  have hqt : W.qt = (1 - κ) / (1 + κ) := qt_eq W
  have hq0 : 0 ≤ W.qt := by rw [hqt]; apply div_nonneg <;> linarith
  have hqle : W.qt ≤ Real.exp (-2 * κ) := by rw [hqt]; exact hq1
  have hqinv : W.qt⁻¹ ≤ Real.exp (2.01 * κ) := by rw [hqt, inv_div]; exact hq2
  set r := Real.exp (-(3 / 2) * κ) with hr
  have hgeom := geom_sum_exp_le hκ0 hκ1
  -- the termwise bound for the outer sums
  have hterm : ∀ s : ℕ, W.qt ^ s * Real.exp (H₀ + κ * s / 2) ≤ Real.exp H₀ * r ^ s := by
    intro s
    calc W.qt ^ s * Real.exp (H₀ + κ * s / 2) ≤
        Real.exp (-2 * κ) ^ s * Real.exp (H₀ + κ * s / 2) := by
          gcongr
      _ = Real.exp H₀ * r ^ s := by
          rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
  refine ⟨?_, ?_, ?_, hqle, hqinv⟩
  · -- left sum
    rw [← sum_range_reflect]
    calc ∑ j ∈ range (W.t + 1), W.qt ^ (W.t - (W.t + 1 - 1 - j)) * ‖E ((W.t + 1 - 1 - j : ℕ) : ℤ)‖ ≤
          ∑ j ∈ range (W.t + 1), Real.exp H₀ * r ^ j := by
          apply sum_le_sum; intro j hj
          have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have e1 : W.t - (W.t + 1 - 1 - j) = j := by omega
          have e2 : ((W.t + 1 - 1 - j : ℕ) : ℤ) = (W.t : ℤ) - j := by omega
          rw [e1, e2]
          exact (mul_le_mul_of_nonneg_left (hc2 j hj').1 (pow_nonneg hq0 _)).trans (hterm j)
      _ = Real.exp H₀ * ∑ j ∈ range (W.t + 1), r ^ j := by rw [mul_sum]
      _ ≤ Real.exp H₀ * (1 / κ) := by gcongr; exact hgeom _
      _ = _ := by ring
  · -- right sum
    have hIcc : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖E k‖ =
        ∑ j ∈ range (W.t + 1), W.qt ^ j * ‖E ((n : ℤ) - W.t + j)‖ := by
      rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range,
        show n + 1 - (n - W.t) = W.t + 1 by omega]
      apply sum_congr rfl; intro j _
      rw [show n - W.t + j - (n - W.t) = j by omega,
        show ((n - W.t + j : ℕ) : ℤ) = (n : ℤ) - W.t + j by omega]
    rw [hIcc]
    calc ∑ j ∈ range (W.t + 1), W.qt ^ j * ‖E ((n : ℤ) - W.t + j)‖ ≤
          ∑ j ∈ range (W.t + 1), Real.exp H₀ * r ^ j := by
          apply sum_le_sum; intro j hj
          have hj' := Nat.lt_succ_iff.mp (mem_range.mp hj)
          exact (mul_le_mul_of_nonneg_left (hc2 j hj').2 (pow_nonneg hq0 _)).trans (hterm j)
      _ = Real.exp H₀ * ∑ j ∈ range (W.t + 1), r ^ j := by rw [mul_sum]
      _ ≤ Real.exp H₀ * (1 / κ) := by gcongr; exact hgeom _
      _ = _ := by ring
  · -- middle sum
    have hIoo : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖E k‖ =
        ∑ j ∈ range (W.u - 1), W.qt⁻¹ ^ (j + 1) * ‖E ((n : ℤ) - W.t - (j + 1 : ℕ))‖ := by
      rw [show Ioo W.t (n - W.t) = Ico (W.t + 1) (n - W.t) by ext k; simp,
        sum_Ico_eq_sum_range, show n - W.t - (W.t + 1) = W.u - 1 by omega, ← sum_range_reflect]
      apply sum_congr rfl; intro j hj
      have hj' := mem_range.mp hj
      rw [show n - W.t - (W.t + 1 + (W.u - 1 - 1 - j)) = j + 1 by omega]
      have e : (((W.t + 1 + (W.u - 1 - 1 - j) : ℕ)) : ℤ) = (n : ℤ) - W.t - ((j + 1 : ℕ) : ℤ) := by
        omega
      rw [e]
    rw [hIoo]
    calc ∑ j ∈ range (W.u - 1), W.qt⁻¹ ^ (j + 1) * ‖E ((n : ℤ) - W.t - (j + 1 : ℕ))‖ ≤
          ∑ j ∈ range (W.u - 1), Real.exp H₀ * r ^ j := by
          apply sum_le_sum; intro j hj
          have hj' := mem_range.mp hj
          have h1 := hc1 (j + 1) (by omega) (by omega)
          calc W.qt⁻¹ ^ (j + 1) * ‖E ((n : ℤ) - W.t - (j + 1 : ℕ))‖ ≤
                Real.exp (2.01 * κ) ^ (j + 1) * Real.exp (H₀ - 64 * κ * (j + 1 : ℕ)) := by
                gcongr
            _ ≤ Real.exp H₀ * r ^ j := by
                rw [hr, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
                apply Real.exp_le_exp.mpr
                push_cast
                nlinarith [Nat.cast_nonneg (α := ℝ) j]
      _ = Real.exp H₀ * ∑ j ∈ range (W.u - 1), r ^ j := by rw [mul_sum]
      _ ≤ Real.exp H₀ * (1 / κ) := by gcongr; exact hgeom _
      _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_part_d__sol := @SymBoolFunc.heights_part_d__sol
