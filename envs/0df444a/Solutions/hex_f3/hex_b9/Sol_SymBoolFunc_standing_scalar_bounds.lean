-- Prove2me | solution 1 for SymBoolFunc.standing_scalar_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:51.638726+00:00
-- url     : https://prove2.me/submissions/bc5f7bf3-e30c-456f-8e05-e5c59719218b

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
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Theorems.hex_5b.hex_ab.Thm_SymBoolFunc_total_drift_bound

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

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

theorem totalDrift_nonneg (P : ℂ[X]) : 0 ≤ totalDrift P :=
  Multiset.sum_nonneg fun x hx ↦ by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

/-- `C_h = 3 + 2L`. -/
noncomputable def sbCh : ℝ := 3 + 2 * sbLg

theorem three_le_sbLg : 3 ≤ sbLg := by
  have := Real.log_nonneg one_le_CDeg; unfold sbLg; linarith

/-- `log d ≤ L ℓ` and `max(1, log 8d²) ≤ C_h ℓ`. -/
theorem log_degree_bound (C : CentralData S) (hM2 : 2 ≤ scaleM Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n) (hΛ1 : 1 ≤ scaleLam Λs n) :
    Real.log C.d ≤ sbLg * ellOf n ∧ max 1 (Real.log (8 * (C.d : ℝ) ^ 2)) ≤ sbCh * ellOf n := by
  have hCD := one_le_CDeg
  have hlogCD : 0 ≤ Real.log CDeg := Real.log_nonneg hCD
  have hℓ1 : 1 < ellOf n := ellOf_gt_one n
  have hM2R : (2 : ℝ) ≤ scaleM Λs n := by exact_mod_cast hM2
  have hR : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hd1 : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hdle : (C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n := C.degree_le
  have hRge : 1 ≤ scaleR Λs n := by rw [hR]; nlinarith
  have hMn : (scaleM Λs n : ℝ) ≤ n := by
    have h3 : (scaleM Λs n : ℝ) ≤ (scaleM Λs n : ℝ) ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_left hRge (by positivity : (0 : ℝ) ≤ (scaleM Λs n : ℝ) ^ 3)
    linarith
  have hlogM : Real.log (scaleM Λs n) ≤ ellOf n := by
    rw [ellOf]; exact Real.log_le_log (by linarith) (by linarith)
  have hlogℓ : Real.log (ellOf n) ≤ ellOf n :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogd : Real.log C.d ≤ sbLg * ellOf n := by
    have hpos : 0 < CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
    have hc : Real.log CDeg ≤ Real.log CDeg * ellOf n := by nlinarith
    calc Real.log C.d ≤ Real.log (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) :=
          Real.log_le_log (by linarith) hdle
      _ = Real.log CDeg + 2 * Real.log (scaleM Λs n) + Real.log (ellOf n) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
            (by positivity), Real.log_pow]; push_cast; ring
      _ ≤ Real.log CDeg * ellOf n + 3 * ellOf n := by linarith
      _ = sbLg * ellOf n := by rw [sbLg]; ring
  have hlog8 : Real.log 8 < 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hLg := three_le_sbLg
  refine ⟨hlogd, max_le ?_ ?_⟩
  · rw [sbCh]; nlinarith
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, sbCh]
    push_cast
    have : 3 ≤ 3 * ellOf n := by linarith
    linarith

/-- Parts (a) and (b) of Proposition `prop:standing-bounds`, apart from the height. -/
theorem standing_scalar_bounds__sol (C : CentralData S) (W : WorkingBlock C) (hM2 : 2 ≤ scaleM Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n) (hΛ1 : 1 ≤ scaleLam Λs n)
    (hΛc8 : 8 * CDeg ≤ cOne * scaleLam Λs n) (hΛcT : sbCT ≤ cOne * scaleLam Λs n) :
    (2 * C.d : ℝ) ≤ Jpar Λs n ∧ Jpar Λs n ≤ uZero Λs n / 4 ∧ uZero Λs n / 4 < W.u / 4 ∧
    totalDrift C.Pc ≤ sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ∧
    sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ≤ ellOf n := by
  have hc1 : 0 < cOne := by unfold cOne; positivity
  have hℓ1 : 1 < ellOf n := ellOf_gt_one n
  have hℓpos : 0 < ellOf n := by linarith
  have hM2R : (2 : ℝ) ≤ scaleM Λs n := by exact_mod_cast hM2
  have hMpos : (0 : ℝ) < scaleM Λs n := by linarith
  have hΛpos : 0 < scaleLam Λs n := by linarith
  have hR : scaleR Λs n = scaleLam Λs n * ellOf n := by
    rw [show scaleLam Λs n = scaleR Λs n / ellOf n from rfl]; field_simp
  have hu0 : uZero Λs n = cOne * (scaleM Λs n : ℝ) ^ 2 * (scaleLam Λs n * ellOf n) := by
    rw [uZero, hR]
  have hd1 : (1 : ℝ) ≤ C.d := by exact_mod_cast C.degree_pos
  have hdle : (C.d : ℝ) ≤ CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n := C.degree_le
  have hlong : uZero Λs n < W.u := by
    have := W.long
    have e : ((n - 2 * W.t : ℕ) : ℝ) = W.u := rfl
    linarith
  have hlogd := (log_degree_bound C hM2 h1 hΛ1).1
  have hlogd0 : 0 ≤ Real.log C.d := Real.log_nonneg hd1
  have hJ : Jpar Λs n ≤ uZero Λs n / 4 := by
    rw [Jpar, hu0]
    calc 2 * CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n =
          (8 * CDeg) * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) / 4 := by ring
      _ ≤ (cOne * scaleLam Λs n) * ((scaleM Λs n : ℝ) ^ 2 * ellOf n) / 4 := by gcongr
      _ = _ := by ring
  have h2d : (2 * C.d : ℝ) ≤ Jpar Λs n := by rw [Jpar]; linarith
  have hdrift := total_drift_bound C W
  have hT0 := totalDrift_nonneg C.Pc
  have huR : (0 : ℝ) < W.u := by
    have : 0 < uZero Λs n := by rw [hu0]; positivity
    linarith
  have hdu : (2 * C.d : ℝ) ≤ W.u / 2 := by linarith
  have hb1 : totalDrift C.Pc ≤ sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u := by
    rw [le_div_iff₀ huR]
    have hdl : (C.d : ℝ) * Real.log C.d ≤
        (CDeg * (scaleM Λs n : ℝ) ^ 2 * ellOf n) * (sbLg * ellOf n) :=
      mul_le_mul hdle hlogd hlogd0 (by have := one_le_CDeg; positivity)
    have : totalDrift C.Pc * W.u ≤ 2 * (totalDrift C.Pc * ((W.u : ℝ) - 2 * C.d)) := by
      have : 0 ≤ totalDrift C.Pc * ((W.u : ℝ) - 4 * C.d) := mul_nonneg hT0 (by linarith)
      linarith
    rw [sbCT]; linarith
  have hb2 : sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ≤ ellOf n := by
    rw [div_le_iff₀ huR]
    have : sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ≤ W.u := by
      have h0 : 0 ≤ (scaleM Λs n : ℝ) ^ 2 * ellOf n := by positivity
      have := mul_le_mul_of_nonneg_right hΛcT h0
      rw [hu0] at hlong
      linarith
    have := mul_le_mul_of_nonneg_left this hℓpos.le
    linarith
  exact ⟨h2d, hJ, by linarith, hb1, hb2⟩

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.standing_scalar_bounds__sol := @SymBoolFunc.standing_scalar_bounds__sol
