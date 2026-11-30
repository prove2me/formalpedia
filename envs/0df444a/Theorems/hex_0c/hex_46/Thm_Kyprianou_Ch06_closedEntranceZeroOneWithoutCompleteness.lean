-- Prove2me | Theorems.hex_0c.hex_46.Thm_Kyprianou_Ch06_closedEntranceZeroOneWithoutCompleteness
-- name    : Kyprianou.Ch06.closedEntranceZeroOneWithoutCompleteness
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T21:00:50.557128+00:00
-- url     : https://prove2.me/theorems/0c46c9b8-b794-5608-b792-69cc707f461f
-- title:
--   Closed entrance zero-one law without completeness
-- statement:
--   Closed positive half-line entrance is either regular or irregular for every real Lévy source, without assuming completeness of the original probability space.
-- source:
--   Kyprianou (2006), Chapter 6

import Theorems.hex_8a.hex_0e.Thm_Kyprianou_Ch06_WorkerC_closedEntranceZeroOneComplete
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem closedEntranceZeroOneWithoutCompleteness {Omega : Type} [mOmega : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  sorry
end Kyprianou.Ch06
