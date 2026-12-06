-- Prove2me | Theorems.hex_41.hex_a2.Thm_Kyprianou_Ch10_Draft_guard_extinction_collapse_rep
-- name    : Kyprianou.Ch10.Draft.guard_extinction_collapse_rep
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T00:19:48.04219+00:00
-- url     : https://prove2.me/theorems/41a27e0c-fd9a-5f59-866c-403e29256896
-- title:
--   Published extinction collapses to zero on a path that never hits zero
-- statement:
--   In the published Chapter 10 layer the first zero hitting time of a path that never hits zero is zero rather than infinite, because the infimum of the empty set is the bottom element. This is the falsification witness for the extinction dependent obligations 10.5, 10.6, 10.9 and 10.12.
-- source:
--   Kyprianou (2006), Chapter 10; falsification witness for the platform definition Kyprianou_Ch10_Core02

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_extinction_collapse_rep :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ Y.process t.toNNReal ω = 0)),
      Kyprianou.Ch10.StageD.extinction Y ω = 0 := by
  sorry
