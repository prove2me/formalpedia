-- Prove2me | Theorems.hex_17.hex_90.Thm_Kyprianou_Ch04_exercise41BinaryContinuousFlatV17
-- name    : Kyprianou.Ch04.exercise41BinaryContinuousFlatV17
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T13:13:41.901461+00:00
-- url     : https://prove2.me/theorems/17901eb2-26c1-4b1d-92f8-ca872d2e89fb
-- title:
--   A continuous binary function is constant on an interval
-- statement:
--   A continuous binary function is constant on an interval
-- source:
--   Kyprianou (2006), Exercise 4.1(ii).

import Mathlib
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
open MeasureTheory ProbabilityTheory Set Filter Topology AvramDividend.Classical Kyprianou.Ch04
open scoped NNReal ENNReal BigOperators Classical Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.exercise41BinaryContinuousFlatV17
    (f : NNReal → ℝ) (hVal : ∀ u, f u = 0 ∨ f u = -1)
    (s t : NNReal) (hst : s ≤ t) (hcont : ContinuousOn f (Icc s t)) :
    f s = f t := by
  sorry
