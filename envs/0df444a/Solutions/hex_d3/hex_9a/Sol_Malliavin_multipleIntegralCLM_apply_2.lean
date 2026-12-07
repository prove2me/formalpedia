-- Prove2me | solution 2 for Malliavin.multipleIntegralCLM_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:49:38.325683+00:00
-- url     : https://prove2.me/submissions/725c9314-28f3-41d1-95db-16dd38898090

import Definitions.hex_c9.hex_8a.Def_Malliavin_IteratedIntegral
import Definitions.hex_8c.hex_4a.Def_Malliavin_MultipleIntegral
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {B : ℝ≥0 → Ω → ℝ}
theorem solution (hB : IsPreBrownianReal B P) (n : ℕ)
    (f : IteratedKernel n) :
    multipleIntegralCLM hB n f = (n.factorial : ℝ) •
      iteratedIntegralCLM hB n
        (symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) n 2 f) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
