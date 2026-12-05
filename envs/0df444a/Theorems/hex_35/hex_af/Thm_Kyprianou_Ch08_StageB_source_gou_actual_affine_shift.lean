-- Prove2me | Theorems.hex_35.hex_af.Thm_Kyprianou_Ch08_StageB_source_gou_actual_affine_shift
-- name    : Kyprianou.Ch08.StageB.source_gou_actual_affine_shift
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:32:08.65893+00:00
-- url     : https://prove2.me/theorems/35af2ecf-f532-590c-8827-97600d8fa73e
-- title:
--   Affine time shift for the actual generalized OU path
-- statement:
--   At deterministic times s ≤ t the generalized OU path equals the exponentially damped state at s plus a measurable functional of the whole shifted path, whose original-path evaluation is the normalized actual Itô integral.
-- source:
--   Kyprianou (2006), Chapter 8, Theorem 8.12, actual conditional transition transform.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_gou_actual_affine_shift {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (M : GOUInput Ω P)
    (s t : ℝ≥0) (hst : s ≤ t) (y : ℝ) :
    let r := M.meanReversion
    let c := Real.exp (-r*((t:ℝ)-(s:ℝ)))
    let K := fun f : ℝ≥0 → ℝ =>
      c * limUnder atTop (fun n => gouItoApprox (fun u (_ : Unit) => f u) r n (t-s) ())
    Measurable K ∧
      (∀ᵐ w ∂P, K (fun u => M.driver.X u w) = c*M.stochasticIntegral (t-s) w) ∧
      (∀ᵐ w ∂P, GOUPath M y t w =
        c*GOUPath M y s w + K (fun u => M.driver.X (s+u) w - M.driver.X s w)) := by sorry
