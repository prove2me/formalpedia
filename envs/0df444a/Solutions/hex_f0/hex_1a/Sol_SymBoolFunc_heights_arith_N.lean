-- Prove2me | solution 1 for SymBoolFunc.heights_arith_N
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:03.096335+00:00
-- url     : https://prove2.me/submissions/e52b9b40-c77a-4eac-a6c2-8f9df6147a1b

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

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem one_le_CDeg : 1 ≤ CDeg := by
  unfold CDeg centralDegreeConstant
  have : 0 ≤ 224 / Real.exp (-(3 / 2 : ℝ)) ^ 2 := by positivity
  linarith

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S}

theorem cOne_pos : 0 < cOne := by unfold cOne; positivity

theorem cEta_pos : 0 < cEta := by
  unfold cEta; have := cOne_pos; positivity

theorem hgtCK_pos : 0 < hgtCK := by
  unfold hgtCK; have := standingConsts.CT_pos; have := cOne_pos; have := cEta_pos; positivity

/-- Pure arithmetic: the condition `N + d_A ≤ B` of Proposition `prop:boundary-mode-separation`. -/
theorem heights_arith_N__sol {N dA K M ℓ Λ w u n σ Sg : ℝ} (hM : 2 ≤ M) (hℓ : 1 < ℓ) (hΛ : 1 ≤ Λ)
    (hw : 1 ≤ w) (hσN : σ * N ≤ 6 * K + 32 * ℓ + σ) (hσ : σ = 128 * u / n) (hn : 0 < n)
    (hSg : Sg = u ^ 2 / n) (hSlo : cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M) ≤ Sg)
    (hK : K ≤ hgtCK * (M * ℓ)) (hdA : dA ≤ 2 * CDeg * M ^ 2 * ℓ)
    (hu : u = w * (cOne * M ^ 2 * (Λ * ℓ)))
    (hΛa : (6 * hgtCK + 32) / (16 * cOne ^ 2) ≤ Λ) (hΛb : (4 * CDeg + 1) / cOne ≤ Λ) :
    N + dA + 1 ≤ u := by
  have hc1 := cOne_pos
  have hCK := hgtCK_pos
  have hCD := one_le_CDeg
  have hupos : 0 < u := by rw [hu]; positivity
  have hσpos : 0 < σ := by rw [hσ]; positivity
  -- `N ≤ (6K + 32ℓ)/σ + 1 ≤ u/2 + 1`
  have h1 : 6 * K + 32 * ℓ ≤ 64 * Sg := by
    have h2 : 6 * K + 32 * ℓ ≤ (6 * hgtCK + 32) * (M * ℓ) := by nlinarith
    have h3 : (6 * hgtCK + 32) * (M * ℓ) ≤ 16 * cOne ^ 2 * Λ * (M * ℓ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * cOne ^ 2)).mp hΛa
      have hMℓ : 0 ≤ M * ℓ := by positivity
      nlinarith
    have h4 : 16 * cOne ^ 2 * Λ * (M * ℓ) ≤ 64 * (cOne ^ 2 / 4 * w ^ 2 * (Λ * ℓ * M)) := by
      have : 1 ≤ w ^ 2 := by nlinarith
      have h5 : 0 ≤ cOne ^ 2 * Λ * (M * ℓ) := by positivity
      nlinarith
    linarith
  have hN : N ≤ u / 2 + 1 := by
    have h2 : σ * N ≤ σ * (u / 2 + 1) := by
      have h3 : 6 * K + 32 * ℓ ≤ σ * (u / 2) := by
        rw [hσ, hSg] at *
        have e : 128 * u / n * (u / 2) = 64 * (u ^ 2 / n) := by field_simp; ring
        rw [e]; exact h1
      nlinarith
    exact le_of_mul_le_mul_left h2 hσpos
  -- `d_A + 2 ≤ u/2`
  have hdA2 : dA + 2 ≤ u / 2 := by
    have h2 : (4 * CDeg + 1) ≤ cOne * Λ := by
      rw [div_le_iff₀ hc1] at hΛb; linarith
    have hM2ℓ : 4 ≤ M ^ 2 * ℓ := by nlinarith
    have h3 : (4 * CDeg + 1) * (M ^ 2 * ℓ) ≤ u := by
      rw [hu]
      have : (4 * CDeg + 1) * (M ^ 2 * ℓ) ≤ cOne * Λ * (M ^ 2 * ℓ) := by
        have : 0 ≤ M ^ 2 * ℓ := by positivity
        nlinarith
      have h4 : cOne * Λ * (M ^ 2 * ℓ) ≤ w * (cOne * M ^ 2 * (Λ * ℓ)) := by
        have : 0 ≤ cOne * Λ * (M ^ 2 * ℓ) := by positivity
        nlinarith
      linarith
    nlinarith
  linarith

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.heights_arith_N__sol := @SymBoolFunc.heights_arith_N__sol
