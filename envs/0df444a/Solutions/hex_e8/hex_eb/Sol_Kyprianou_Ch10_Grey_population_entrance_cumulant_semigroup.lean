-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_entrance_cumulant_semigroup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:17:22.129863+00:00
-- url     : https://prove2.me/submissions/02a8862f-d163-47a4-ba78-b56f6ad5cf6c

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_7a.hex_c4.Thm_Kyprianou_Ch10_Grey_population_entrance_cumulant_zero_law
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution {Ω : Type} [m : MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (s t : Time) (hp : 0 < Y.law 1 {w | Y.process t w = 0}) :
    let v := fun r : Time => Real.toNNReal (-Real.log (Y.law 1 {w | Y.process r w = 0}).toReal)
    v (s+t) = Real.toNNReal (u (s : ℝ) (v t)) := by
  let v := fun r : Time => Real.toNNReal (-Real.log (Y.law 1 {w | Y.process r w = 0}).toReal)
  let P := Y.law 1
  let B : Set Mass := {0}
  have hB : MeasurableSet B := measurableSet_singleton _
  have hK (z : Mass) : extendedTransition Y t z B = expNegMass (v t) z := by
    by_cases hz : z = ⊤
    · simp [extendedTransition,hz,B,expNegMass,Measure.dirac_apply']
    · rw [show extendedTransition Y t z = transition Y t z.toNNReal by simp [extendedTransition,hz],
        transition,Measure.map_apply (Y.measurable_coordinate t) hB]
      change Y.law z.toNNReal {w | Y.process t w = 0} = _
      rw [Kyprianou.Ch10.Grey.population_entrance_cumulant_zero_law Y T ⟨u,hu,hL⟩ t hp z.toNNReal]
      simp only [expNegMass,hz,if_false]
      rfl
  have H := hM s t 1 Set.univ B MeasurableSet.univ hB
  rw [Set.univ_inter,Measure.restrict_univ] at H
  simp_rw [hK] at H
  change Y.law 1 {w | Y.process (s+t) w = 0} = laplace Y 1 s (v t) at H
  rw [hL] at H
  have H' : Y.law 1 {w | Y.process (s+t) w = 0} = ENNReal.ofReal (Real.exp (-u (s : ℝ) (v t))) := by
    simpa [expNegMass,Real.coe_toNNReal _ (hu.2 _ s.coe_nonneg _).1] using H
  change v (s+t) = _
  simp only [v,H',ENNReal.toReal_ofReal (Real.exp_pos _).le,Real.log_exp,neg_neg]
