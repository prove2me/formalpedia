-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_conditional_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T16:16:28.482237+00:00
-- url     : https://prove2.me/submissions/a9cf3779-6470-48c7-bbf8-da137212a400

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_53.hex_fd.Thm_Kyprianou_Ch10_Grey_actual_population_transition_kernel
import Theorems.hex_7d.hex_87.Thm_Kyprianou_Ch10_Grey_population_markov_restricted_law
import Mathlib.MeasureTheory.Measure.GiryMonad

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hB : HasBranching Y) (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ)
    (hL : ∀ z t q : Time, laplace Y z t q = expNegMass (u t q).toNNReal (z : Mass))
    (x s t q : Time) (A : Set Ω) (hA : MeasurableSet[naturalPast Y s] A) :
    (∫⁻ w in A, expNegMass q (Y.process (s+t) w) ∂Y.law x) =
      ∫⁻ w in A, expNegMass (u t q).toNNReal (Y.process s w) ∂Y.law x := by
  let P := (Y.law x).restrict A
  let K := extendedTransition Y t
  have hK : Measurable K := actual_population_transition_kernel Y hB t
  have hm (a : Time) : Measurable (expNegMass a) := by
    unfold expNegMass
    exact Measurable.ite (measurableSet_singleton ⊤) measurable_const (by fun_prop)
  have hV (z : Mass) : (∫⁻ w, expNegMass q w ∂K z) = expNegMass (u t q).toNNReal z := by
    by_cases hz : z = ⊤
    · simp [K,extendedTransition,hz,lintegral_dirac' _ (hm q),expNegMass]
    · rw [show K z = transition Y t z.toNNReal by simp [K,extendedTransition,hz],
        transition,lintegral_map (hm q) (Y.measurable_coordinate t)]
      simpa only [laplace,ENNReal.coe_toNNReal hz] using hL z.toNNReal t q
  have hP := population_markov_restricted_law Y hB hM x s t A hA
  change (∫⁻ w, expNegMass q (Y.process (s+t) w) ∂P) = _
  rw [← lintegral_map (hm q) (Y.measurable_coordinate _),hP,
      Measure.lintegral_bind hK.aemeasurable (hm q).aemeasurable]
  simp_rw [hV]
  exact lintegral_map (hm _) (Y.measurable_coordinate s)
