-- Prove2me | solution 1 for Kyprianou.Ch05.positivePoissonUnitJumpCampbellV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:05:56.293143+00:00
-- url     : https://prove2.me/submissions/3c523711-bac3-4d69-9e75-e0cf4ab69eb7

import Theorems.hex_9a.hex_94.Thm_ProbabilityTheory_lintegral_lintegral_poissonRandomMeasure
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_81.hex_35.Def_LeanLevy_RandomMeasure_PoissonFiltration
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology Classical
set_option autoImplicit false
/-- Unit strip Poisson jump mass has Levy first moment -/
theorem solution
    {Lambda : Type} [MeasurableSpace Lambda]
    (Q : Measure Lambda) [IsProbabilityMeasure Q]
    (Pi : Measure Real) [SigmaFinite Pi]
    (K : Nat → Lambda → Nat) (Z : Nat → Nat → Lambda → Real × Real)
    (hd : IsPoissonPointFamily K Z ((volume : Measure Real).prod Pi) Q) :
    (∫⁻ w, (∫⁻ z in Ioc (0 : Real) 1 ×ˢ Ioi (0 : Real),
      ENNReal.ofReal z.2 ∂(poissonRandomMeasure K Z w)) ∂Q) =
      ∫⁻ z in Ioi (0 : Real), ENNReal.ofReal z ∂Pi := by
  let S := Ioc (0 : Real) 1 ×ˢ Ioi (0 : Real)
  have hs : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioi
  have hf : Measurable (fun z : Real × Real => ENNReal.ofReal z.2) := by fun_prop
  change (∫⁻ w, ∫⁻ z in S, ENNReal.ofReal z.2 ∂(poissonRandomMeasure K Z w) ∂Q) = _
  calc
    _ = ∫⁻ w, ∫⁻ z, S.indicator (fun z : Real × Real => ENNReal.ofReal z.2) z
          ∂(poissonRandomMeasure K Z w) ∂Q := by
          apply lintegral_congr
          intro w
          rw [lintegral_indicator hs]
    _ = ∫⁻ z, S.indicator (fun z : Real × Real => ENNReal.ofReal z.2) z
          ∂((volume : Measure Real).prod Pi) :=
        ProbabilityTheory.lintegral_lintegral_poissonRandomMeasure hd (hf.indicator hs)
    _ = _ := by
      rw [lintegral_indicator hs]
      change ∫⁻ z, ENNReal.ofReal z.2 ∂(((volume : Measure Real).prod Pi).restrict S) = _
      rw [← Measure.prod_restrict]
      rw [lintegral_prod _ hf.aemeasurable]
      simp [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
