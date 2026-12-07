-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compound_transition_floor_and_atom
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:17:48.227409+00:00
-- url     : https://prove2.me/submissions/98ea19fd-01d6-4186-8412-550b8da1a84c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_a8.hex_d3.Thm_Kyprianou_Ch10_Grey_nonnegative_laplace_deterministic_lower_bound
import Theorems.hex_40.hex_e7.Thm_Kyprianou_Ch10_Grey_shifted_laplace_recovers_boundary_atom

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (t : Time) (u : Time → ℝ) (c k : ℝ)
    (hL : ∀ (x q : Time), laplace Y x t q = expNegMass (u q).toNNReal (x : Mass))
    (hLo : ∀ q : Time, (q : ℝ)*Real.exp (-c*(t : ℝ)) ≤ u q)
    (hK : Tendsto (fun q : Time => u q - (q : ℝ)*Real.exp (-c*(t : ℝ))) atTop (nhds k))
    (x : Time) :
    let a := ((x : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal
    (∀ᵐ z ∂transition Y t x, (a : Mass) ≤ z) ∧
    transition Y t x {(a : Mass)} = ENNReal.ofReal (Real.exp (-((x : ℝ)*k))) := by
  let a := ((x : ℝ)*Real.exp (-c*(t : ℝ))).toNNReal
  let P := transition Y t x
  letI : IsProbabilityMeasure (Y.law x) := Y.probability x
  letI : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map (Y.measurable_coordinate t).aemeasurable
  have hAR : (a : ℝ) = (x : ℝ)*Real.exp (-c*(t : ℝ)) :=
    Real.coe_toNNReal _ (mul_nonneg x.coe_nonneg (Real.exp_pos _).le)
  have hu (q : Time) : 0 ≤ u q := (mul_nonneg q.coe_nonneg (Real.exp_pos _).le).trans (hLo q)
  have hE (q : Time) : (∫⁻ z, expNegMass q z ∂P) =
      ENNReal.ofReal (Real.exp (-(u q*(x : ℝ)))) := by
    have hm : Measurable (expNegMass q) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    rw [show P = (Y.law x).map (Y.process t) from rfl,lintegral_map hm (Y.measurable_coordinate t)]
    change laplace Y x t q = _
    simp [hL,expNegMass,Real.coe_toNNReal _ (hu q)]
  have hLow : ∀ᵐ z ∂P, (a : Mass) ≤ z := by
    apply nonnegative_laplace_deterministic_lower_bound P a
    intro q
    rw [hE,hAR]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    simpa [mul_comm,mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_right (hLo q) x.coe_nonneg
  refine ⟨hLow,?_⟩
  have hT := shifted_laplace_recovers_boundary_atom P a hLow
  have hEq (q : Time) : ENNReal.ofReal (Real.exp ((q : ℝ)*(a : ℝ))) * ∫⁻ z, expNegMass q z ∂P =
      ENNReal.ofReal (Real.exp (-((x : ℝ)*(u q-(q : ℝ)*Real.exp (-c*(t : ℝ)))))) := by
    rw [hE,hAR,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    congr 2
    ring
  simp_rw [hEq] at hT
  have H := Real.continuous_exp.continuousAt.tendsto.comp ((hK.const_mul (-(x : ℝ))))
  have J := ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
  apply tendsto_nhds_unique hT
  simpa [Function.comp_def,neg_mul] using J
