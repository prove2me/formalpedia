-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.extended_exponential_jensen
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:51:25.440601+00:00
-- url     : https://prove2.me/submissions/8bb86b90-d8ea-4b2b-9ebe-ee84923f1685

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z) :
    Immigration.expNegExtended (∫⁻ w, Z w ∂P) ≤ ∫⁻ w, Immigration.expNegExtended (Z w) ∂P := by
  by_cases hT : (∫⁻ w, Z w ∂P) = ⊤
  · simp [Immigration.expNegExtended,hT]
  have hfin : ∀ᵐ w ∂P, Z w ≠ ⊤ := (ae_lt_top hZ hT).mono fun _ h => h.ne
  let U := fun w => (Z w).toReal
  have hU : Integrable U P := integrable_toReal_of_lintegral_ne_top hZ.aemeasurable hT
  have hEm : Measurable (fun w => Real.exp (-U w)) := by
    exact Real.continuous_exp.measurable.comp ((hZ.ennreal_toReal).neg)
  have hE : Integrable (fun w => Real.exp (-U w)) P := by
    refine (integrable_const (1 : ℝ)).mono' hEm.aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg)
  have hJ₀ := ConvexOn.map_integral_le convexOn_exp (μ := P) (f := fun w => -U w)
    Real.continuous_exp.continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) hU.neg hE
  have hJ : Real.exp (-(∫ w, U w ∂P)) ≤ ∫ w, Real.exp (-U w) ∂P := by
    simpa [integral_neg] using hJ₀
  have hInt : (∫ w, U w ∂P) = (∫⁻ w, Z w ∂P).toReal :=
    integral_toReal hZ.aemeasurable (hfin.mono fun _ h => h.lt_top)
  have hRight : (∫⁻ w, Immigration.expNegExtended (Z w) ∂P) =
      ENNReal.ofReal (∫ w, Real.exp (-U w) ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hE (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact lintegral_congr_ae (hfin.mono fun w hw => by simp [Immigration.expNegExtended,U,hw])
  rw [hRight, Immigration.expNegExtended, if_neg hT]
  apply ENNReal.ofReal_le_ofReal
  rwa [← hInt]
