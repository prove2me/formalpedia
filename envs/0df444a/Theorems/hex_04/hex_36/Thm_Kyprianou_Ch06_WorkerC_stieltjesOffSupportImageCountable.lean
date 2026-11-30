-- Prove2me | Theorems.hex_04.hex_36.Thm_Kyprianou_Ch06_WorkerC_stieltjesOffSupportImageCountable
-- name    : Kyprianou.Ch06.WorkerC.stieltjesOffSupportImageCountable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:59:14.159117+00:00
-- url     : https://prove2.me/theorems/04364647-db49-58dd-b437-ed3ee3cfd0be
-- title:
--   Stieltjes clock values off its support form a countable set
-- statement:
--   The image of the complement of the support of a Stieltjes clock under the clock is countable. This shows the time spent outside the support pushes forward to an atomic measure in inverse-clock coordinates.
-- source:
--   Kyprianou (2006), Corollary 6.11, deterministic inverse-clock decomposition.

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.stieltjesOffSupportImageCountable (f : StieltjesFunction NNReal) :
    (f '' f.measure.supportᶜ).Countable := by
  sorry
