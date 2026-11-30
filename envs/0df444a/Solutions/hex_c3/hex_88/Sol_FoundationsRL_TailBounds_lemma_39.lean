-- Prove2me | solution 1 for FoundationsRL.TailBounds.lemma_39
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:45:43.345035+00:00
-- url     : https://prove2.me/submissions/a25bd656-cc50-461b-896b-bb8a6544abd2

import Mathlib
import Definitions.hex_24.hex_de.Def_HighDimStat_TailBounds_IsSubGaussian
import Theorems.hex_69.hex_e0.Thm_DonskerVaradhan_integral_sub_klDiv_le_log_integral_exp
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

theorem L39_arith (d K s : ℝ) (hK : 0 ≤ K) (hs : 0 ≤ s)
    (h : ∀ l : ℝ, l * d ≤ K + s * l ^ 2 / 2) : |d| ≤ Real.sqrt (2 * s * K) := by
  rcases eq_or_lt_of_le hs with hs0 | hspos
  · subst hs0
    by_contra hne
    have hd : d ≠ 0 := by
      intro hd; subst hd; simp at hne
    have := h ((K + 1) / d)
    rw [div_mul_cancel₀ _ hd] at this
    linarith
  · apply Real.abs_le_sqrt
    have := h (d / s)
    have e : d / s * d = d ^ 2 / s := by ring
    have e2 : s * (d / s) ^ 2 / 2 = d ^ 2 / s / 2 := by field_simp
    rw [e, e2] at this
    have h3 : d ^ 2 / s ≤ 2 * K := by linarith
    rw [div_le_iff₀ hspos] at h3
    nlinarith

theorem solution (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (σ : ℝ)
    (hP : HighDimStat.TailBounds.IsSubGaussian (fun x : ℝ => x) P σ)
    (hQ : HighDimStat.TailBounds.IsSubGaussian (fun x : ℝ => x) Q σ)
    (hKL : klDiv P Q ≠ ∞) :
    |∫ x, x ∂P - ∫ x, x ∂Q| ≤ Real.sqrt (2 * σ ^ 2 * (klDiv P Q).toReal) := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hKL
  set mQ := ∫ x, x ∂Q
  apply L39_arith _ _ _ ENNReal.toReal_nonneg (sq_nonneg σ)
  intro l
  have hint : Integrable (fun x : ℝ => l * (x - mQ)) P :=
    ((hP.1.sub (integrable_const mQ)).const_mul l)
  have hDV := DonskerVaradhan.integral_sub_klDiv_le_log_integral_exp (μ := Q) (Q := P)
    (f := fun x => l * (x - mQ)) hac (hQ.2.1 l) hint hllr
  have hcalc : ∫ x, l * (x - mQ) ∂P = l * (∫ x, x ∂P - mQ) := by
    rw [integral_const_mul, integral_sub hP.1 (integrable_const mQ)]
    simp
  have hpos : 0 < ∫ x, Real.exp (l * (x - mQ)) ∂Q :=
    integral_exp_pos (hQ.2.1 l)
  have hlog : Real.log (∫ x, Real.exp (l * (x - mQ)) ∂Q) ≤ σ ^ 2 * l ^ 2 / 2 := by
    have := hQ.2.2 l
    calc Real.log (∫ x, Real.exp (l * (x - mQ)) ∂Q)
        ≤ Real.log (Real.exp (σ ^ 2 * l ^ 2 / 2)) := Real.log_le_log hpos this
      _ = _ := Real.log_exp _
  rw [hcalc] at hDV
  linarith
