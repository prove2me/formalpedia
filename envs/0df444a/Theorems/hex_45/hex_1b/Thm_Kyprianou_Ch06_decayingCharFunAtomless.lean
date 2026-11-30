-- Prove2me | Theorems.hex_45.hex_1b.Thm_Kyprianou_Ch06_decayingCharFunAtomless
-- name    : Kyprianou.Ch06.decayingCharFunAtomless
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:12:22.691256+00:00
-- url     : https://prove2.me/theorems/451b964d-c723-5a38-bf73-c0d1d3f7a67e
-- title:
--   A probability law with a decaying characteristic function has no atom at zero
-- statement:
--   A probability law with a decaying characteristic function has no atom at zero
-- source:
--   Kyprianou (2006), Exercise 6.6, p.176 and worked solution p.332; characteristic-function inversion and complex Frullani integral.

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem decayingCharFunAtomless
    (Q : Measure ℝ) [IsProbabilityMeasure Q]
    (hDecay : Tendsto (charFun Q) atTop (nhds (0 : ℂ))) :
    Q {0} = 0 := by
  sorry
end Kyprianou.Ch06
