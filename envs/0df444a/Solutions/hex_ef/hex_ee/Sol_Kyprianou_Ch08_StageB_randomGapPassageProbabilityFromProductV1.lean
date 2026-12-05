-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.randomGapPassageProbabilityFromProductV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:45:04.516544+00:00
-- url     : https://prove2.me/submissions/2f527fa8-784e-4067-95d4-cd535baceab2

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FunProp

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω I : Type} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) (E : Set Ω) [IsFiniteMeasure P]
    (G : Ω → ℝ) (Y Z : Ω → I → ℝ)
    (hG : AEMeasurable G (P.restrict E))
    (hY : AEMeasurable Y (P.restrict E))
    (hZ : AEMeasurable Z P)
    (hprod : Measure.map (fun w => (G w, Y w)) (P.restrict E) =
      (Measure.map G (P.restrict E)).prod (Measure.map Z P))
    (hG0 : ∀ᵐ w ∂(P.restrict E), 0 ≤ G w) (r : ℝ)
    (hfixed : ∀ g : ℝ, 0 ≤ g →
      P {w | ∃ i : I, g < Z w i} = ENNReal.ofReal (Real.exp (-(r*g)))) :
    (P.restrict E) {w | ∃ i : I, G w < Y w i} =
      ∫⁻ w, ENNReal.ofReal (Real.exp (-(r*G w))) ∂(P.restrict E) := by
  let μ := P.restrict E
  let B : Set (ℝ × (I → ℝ)) := {p | ∃ i : I, p.1 < p.2 i}
  let ν := Measure.map Z P
  have hB : MeasurableSet B := by
    rw [show B = ⋃ i : I, {p : ℝ × (I → ℝ) | p.1 < p.2 i} by
      ext p
      simp only [B, mem_setOf_eq, mem_iUnion]]
    exact MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  have hsec (g : ℝ) (hg : 0 ≤ g) :
      ν (Prod.mk g ⁻¹' B) = ENNReal.ofReal (Real.exp (-(r*g))) := by
    rw [Measure.map_apply_of_aemeasurable hZ (hB.preimage measurable_prodMk_left)]
    exact hfixed g hg
  calc
    _ = (Measure.map (fun w => (G w, Y w)) μ) B :=
      (Measure.map_apply_of_aemeasurable (hG.prodMk hY) hB).symm
    _ = (∫⁻ g, ν (Prod.mk g ⁻¹' B) ∂(Measure.map G μ)) := by
      rw [hprod, Measure.prod_apply hB]
    _ = (∫⁻ w, ν (Prod.mk (G w) ⁻¹' B) ∂μ) :=
      lintegral_map' ((measurable_measure_prodMk_left hB).aemeasurable) hG
    _ = _ := by
      apply lintegral_congr_ae
      exact hG0.mono fun w hw => hsec (G w) hw
