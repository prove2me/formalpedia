-- Prove2me | Theorems.hex_1a.hex_a3.Thm_admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1
-- name    : admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:11:08.1611+00:00
-- url     : https://prove2.me/theorems/1aa33721-a521-54a9-918b-75d89dbb04c8
-- title:
--   The finite inverse clock range recovers the maximum contacts
-- statement:
--   For an increasing zero-start clock whose Stieltjes support is the closed maximum contact set, the closure of its finite inverse values is exactly that same contact set.
-- source:
--   Kyprianou (2006), Chapter 7, Theorem 7.7

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped Topology NNReal ENNReal
set_option autoImplicit false

theorem admissibleZeroStartClockFiniteInverseRangeEqContactClosureV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal) (w : Ω)
    (h0 : L 0 w = 0) (hL : Monotone (fun t => L t w))
    (hSupp : HasLocalTimeSupportAtMaximum X L w) :
    closure {u : NNReal | ∃ l : NNReal, inverseLocalTime L l w = (u : WithTop NNReal)} =
      closure (MaximumContactTimes X w) := by sorry
