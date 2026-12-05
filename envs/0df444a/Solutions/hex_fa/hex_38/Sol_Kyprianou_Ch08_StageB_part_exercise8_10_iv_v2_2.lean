-- Prove2me | solution 2 for Kyprianou.Ch08.StageB.part_exercise8_10_iv_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:34:35.468086+00:00
-- url     : https://prove2.me/submissions/a042ba51-efd8-439c-956c-fff2e757e50e

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_e7.hex_7b.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_i_v2
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_11.hex_25.Thm_Kyprianou_Ch08_StageB_sourceSurvivalScaleFromPositiveDriftV1
import Theorems.hex_43.hex_7e.Thm_Kyprianou_Ch08_StageB_lastExitPositiveInitialWeightedPotentialV1
import Theorems.hex_11.hex_0a.Thm_Kyprianou_Ch08_StageB_discountedLastExitSubtractAtomV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution : exercise8_10_iv := by
  intro Ω mΩ P hP D ψ W hψ hW hDrift
  obtain ⟨d,hd,hSurv⟩ := sourceSurvivalScaleFromPositiveDriftV1 Ω P D ψ W hψ hW hDrift
  refine ⟨d,hd,?_⟩
  intro q y hq hy
  rw [discountedLastExitSubtractAtomV1 P D ψ hψ q y hq,
    part_exercise8_10_i_v2 Ω P D ψ W hψ hW hDrift q y hq, hSurv y hy.le]
  have he : (∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q (W q) (x-y) *
      (P {w | NeverNegative D.X x w}).toReal) =
      ∫ x in Ici (0 : ℝ), unrestrictedPotentialDensity ψ q (W q) (x-y) * (d * W 0 x) := by
    apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    simpa only [hSurv x (show 0 ≤ x from hx)]
  rw [he, lastExitPositiveInitialWeightedPotentialV1 ψ (W 0) (W q) d q y hq hy
    (hW 0 le_rfl) (hW q hq.le) (sourceUpperPassageTransformV1 Ω P D ψ hψ).1]
  ring
