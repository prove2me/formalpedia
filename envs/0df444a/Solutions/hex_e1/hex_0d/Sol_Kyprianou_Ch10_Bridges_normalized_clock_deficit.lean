-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.normalized_clock_deficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:31:06.597196+00:00
-- url     : https://prove2.me/submissions/486c392c-c607-490f-b293-db3538805875

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (Z : Ω → Time) (hZ : Measurable Z) (q : Time)
    (d : ℝ) (hd : 0 < d) :
    let F := fun w => (1 - Real.exp (-((q : ℝ) * (Z w : ℝ)))) / d
    (∫⁻ w, ENNReal.ofReal (F w) ∂μ) =
      (∫⁻ w, 1 - expNegMass q (Z w : Mass) ∂μ) / ENNReal.ofReal d ∧
    (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal (∫ w, F w ∂μ) := by
  let g := fun w => Real.exp (-((q : ℝ) * (Z w : ℝ)))
  let F := fun w => (1 - g w) / d
  have hgp (w : Ω) : 0 < g w := Real.exp_pos _
  have hg1 (w : Ω) : g w ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg (Z w).coe_nonneg))
  have hF0 (w : Ω) : 0 ≤ F w := div_nonneg (sub_nonneg.mpr (hg1 w)) hd.le
  have hg : Measurable g := by dsimp [g];fun_prop
  have hF : Measurable F := (measurable_const.sub hg).div_const _
  change (∫⁻ w, ENNReal.ofReal (F w) ∂μ) =
      (∫⁻ w, 1 - expNegMass q (Z w : Mass) ∂μ) / ENNReal.ofReal d ∧
    (∫⁻ w, ENNReal.ofReal (F w) ∂μ) = ENNReal.ofReal (∫ w, F w ∂μ)
  constructor
  · have he (w : Ω) : ENNReal.ofReal (F w) =
        (1 - expNegMass q (Z w : Mass)) * (ENNReal.ofReal d)⁻¹ := by
      rw [← div_eq_mul_inv, show F w = (1 - g w) / d from rfl, ENNReal.ofReal_div_of_pos hd,
        ENNReal.ofReal_sub _ (hgp w).le, ENNReal.ofReal_one]
      simp [expNegMass,g]
    simp_rw [he]
    apply lintegral_mul_const
    have hf (w : Ω) : expNegMass q (Z w : Mass) = ENNReal.ofReal (g w) := by simp [expNegMass,g]
    simp_rw [hf]
    exact measurable_const.sub (ENNReal.measurable_ofReal.comp hg)
  · have hi : Integrable F μ := by
      apply (integrable_const (1/d : ℝ)).mono' hF.aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hF0 w)]
        exact div_le_div_of_nonneg_right (sub_le_self _ (hgp w).le) hd.le
    exact (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hF0)).symm
