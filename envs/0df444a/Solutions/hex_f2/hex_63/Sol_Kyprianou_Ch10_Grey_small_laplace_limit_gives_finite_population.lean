-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.small_laplace_limit_gives_finite_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:17:46.720401+00:00
-- url     : https://prove2.me/submissions/163dc6b8-99bd-4b87-abe2-9d8c47226ef8

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → Mass) (hZ : Measurable Z)
    (hL : Tendsto (fun θ : Time => ∫⁻ w, expNegMass θ (Z w) ∂P)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 1)) :
    ∀ᵐ w ∂P, Z w ≠ ⊤ := by
  have hm (θ : Time) : Measurable (fun w => expNegMass θ (Z w)) := by
    have h : Measurable (expNegMass θ) := by
      unfold expNegMass
      exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
    exact h.comp hZ
  have hb (θ : Time) (z : Mass) : expNegMass θ z ≤ 1 := by
    unfold expNegMass
    split
    · exact zero_le_one
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg θ.coe_nonneg ENNReal.toReal_nonneg)))
  have hc (z : Mass) : Continuous (fun θ : Time => expNegMass θ z) := by
    by_cases hz : z = ⊤
    · simpa only [expNegMass,hz,if_true] using (continuous_const : Continuous (fun _ : Time => (0 : Mass)))
    · simp only [expNegMass,if_neg hz]
      exact ENNReal.continuous_ofReal.comp (by fun_prop)
  have h : Tendsto (fun θ : Time => ∫⁻ w, expNegMass θ (Z w) ∂P)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds (∫⁻ w, expNegMass 0 (Z w) ∂P)) :=
    tendsto_lintegral_filter_of_dominated_convergence (fun _ => (1 : Mass))
      (Eventually.of_forall hm) (Eventually.of_forall fun θ => Eventually.of_forall fun w => hb θ (Z w))
      (by simp) (Eventually.of_forall fun w => (hc (Z w)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have HE := tendsto_nhds_unique h hL
  have hF : (fun w => expNegMass 0 (Z w)) = {w | Z w ≠ ⊤}.indicator (fun _ => (1 : Mass)) := by
    funext w
    by_cases hw : Z w = ⊤ <;> simp [expNegMass,hw]
  have hSet : MeasurableSet {w | Z w ≠ ⊤} := (hZ (measurableSet_singleton ⊤)).compl
  rw [hF] at HE
  change (∫⁻ w, {w | Z w ≠ ⊤}.indicator (1 : Ω → Mass) w ∂P) = 1 at HE
  rw [lintegral_indicator_one hSet] at HE
  exact (mem_ae_iff_prob_eq_one hSet).mpr HE
