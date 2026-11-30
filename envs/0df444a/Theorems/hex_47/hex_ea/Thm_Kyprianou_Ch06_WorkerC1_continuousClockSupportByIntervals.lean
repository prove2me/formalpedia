-- Prove2me | Theorems.hex_47.hex_ea.Thm_Kyprianou_Ch06_WorkerC1_continuousClockSupportByIntervals
-- name    : Kyprianou.Ch06.WorkerC1.continuousClockSupportByIntervals
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:09:23.97526+00:00
-- url     : https://prove2.me/theorems/47ea21b6-0359-5e31-8c2b-59d00d73de03
-- title:
--   Exact Stieltjes support from contact interval increments
-- statement:
--   For a continuous nondecreasing clock initially zero, constancy on contact-free right-closed intervals and strict growth on every interval containing a contact before its right endpoint give the exact support of its Stieltjes measure.
-- source:
--   Kyprianou (2006), Theorem 6.7, continuous local time construction.

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.continuousClockSupportByIntervals
    (C : Set NNReal) (h0 : 0 ∈ C)
    (L : NNReal → NNReal) (hc : Continuous L) (hm : Monotone L)
    (hz : L 0 = 0)
    (hflat : ∀ a b : NNReal, a ≤ b → (C ∩ Ioc a b = ∅) → L a = L b)
    (hpos : ∀ a b : NNReal, a < b → (C ∩ Ico a b).Nonempty → L a < L b) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (L t : Real)) ∧
      (f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac 0).support = closure C := by
  sorry
