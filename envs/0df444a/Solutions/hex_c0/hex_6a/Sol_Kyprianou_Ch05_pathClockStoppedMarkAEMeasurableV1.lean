-- Prove2me | solution 1 for Kyprianou.Ch05.pathClockStoppedMarkAEMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T18:27:41.533361+00:00
-- url     : https://prove2.me/submissions/43badcca-eeb0-4067-a188-d9ede89b660a

import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_d6.hex_d7.Thm_Kyprianou_Ch02_cadlagWholePathAEMeasurableOfCoordinatesV1
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology
/-- The universal measurable right-time evaluation gives jointly measurable stopped marks and shifted future path versions, which agree on the common cadlag event. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (Y : NNReal → Omega → ℝ) (hY : IsLevyProcess Y P)
    (T : (NNReal → ℝ) → ENNReal) (hT : Measurable T) :
    let r := fun w => (T (fun u => Y u w)).toNNReal
    let I := fun w => (r w,Y (r w) w)
    let V := fun w u => Y (r w+u) w-Y (r w) w
    AEMeasurable I P ∧ AEMeasurable V P := by
  dsimp only
  obtain ⟨E,hEm,hE⟩ := Kyprianou.Ch02.measurableUniversalRightTimeEvaluationV1
  let W : Omega → (NNReal → ℝ) := fun w u => Y u w
  have hcoord (t : NNReal) : AEMeasurable (Y t) P := by
    have hd := (hY.stationary_increments 0 t).aemeasurable_fst
    have heq : ProbabilityTheory.increment Y 0 t = Y t := by
      funext w
      simp [ProbabilityTheory.increment,hY.start_zero]
    simpa only [zero_add,heq] using hd
  have hW : AEMeasurable W P :=
    Kyprianou.Ch02.cadlagWholePathAEMeasurableOfCoordinatesV1 P Y hY.cadlag_ae
      hcoord
  let r : (NNReal → ℝ) → NNReal := fun f => (T f).toNNReal
  have hr : Measurable r := ENNReal.measurable_toNNReal.comp hT
  have hI : Measurable (fun f : NNReal → ℝ => (r f,E (f,r f))) :=
    hr.prodMk (hEm.comp (measurable_id.prodMk hr))
  have hV : Measurable (fun (f : NNReal → ℝ) (u : NNReal) =>
      E (f,r f+u)-E (f,r f)) := by
    apply measurable_pi_lambda
    intro u
    exact (hEm.comp (measurable_id.prodMk (hr.add measurable_const))).sub
      (hEm.comp (measurable_id.prodMk hr))
  constructor
  · apply (hI.comp_aemeasurable hW).congr
    filter_upwards [hY.cadlag_ae] with w hw
    change (r (W w), E (W w,r (W w))) = (r (W w),Y (r (W w)) w)
    rw [hE (W w) (fun t => (hw t).1)]
  · apply (hV.comp_aemeasurable hW).congr
    filter_upwards [hY.cadlag_ae] with w hw
    funext u
    change E (W w,r (W w)+u)-E (W w,r (W w)) =
      Y (r (W w)+u) w-Y (r (W w)) w
    rw [hE (W w) (fun t => (hw t).1),hE (W w) (fun t => (hw t).1)]
