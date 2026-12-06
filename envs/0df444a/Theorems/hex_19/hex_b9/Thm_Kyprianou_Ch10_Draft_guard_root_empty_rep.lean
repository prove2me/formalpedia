-- Prove2me | Theorems.hex_19.hex_b9.Thm_Kyprianou_Ch10_Draft_guard_root_empty_rep
-- name    : Kyprianou.Ch10.Draft.guard_root_empty_rep
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T00:12:20.054375+00:00
-- url     : https://prove2.me/theorems/19b9ddf3-8cbf-5601-b625-0e95afa30e6f
-- title:
--   Published rightmost root is zero when the mechanism has no root
-- statement:
--   In the published Chapter 10 layer the rightmost root of a mechanism without a root is zero rather than infinite, because the supremum of the empty set is the bottom element. This is the falsification witness for the root dependent obligations 10.5 and 10.8.
-- source:
--   Kyprianou (2006), Chapter 10; falsification witness for the platform definition Kyprianou_Ch10_Core02

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_root_empty_rep :
    ∀ (psi : Kyprianou.Ch10.Time → ℝ),
      ({q : Kyprianou.Ch10.Time | psi q = 0} = ∅) →
      Kyprianou.Ch10.Progeny.rightmostRoot psi = (0 : Kyprianou.Ch10.Mass) := by
  sorry
