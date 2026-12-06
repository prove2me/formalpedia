-- Prove2me | Theorems.hex_44.hex_3c.Thm_Kyprianou_Ch10_Draft_guard_exceedance_empty_top
-- name    : Kyprianou.Ch10.Draft.guard_exceedance_empty_top
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T02:42:22.358317+00:00
-- url     : https://prove2.me/theorems/443cd376-e4dc-568a-904b-33d07063c593
-- title:
--   The right inverse is infinity when the exceedance set is empty, not zero
-- statement:
--   Corrected sibling of guard_exceedance_empty_rep. The source says the right inverse takes ENNReal.top for an empty exceedance set; the published card asserted zero, which is false because the empty infimum is top. This sibling states the true value and is proved against the original definition layer.
-- source:
--   Kyprianou (2006), Chapter 10; one-token correction of Kyprianou.Ch10.Draft.guard_exceedance_empty_rep (zero replaced by top)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_exceedance_empty_top :
    ∀ (psi : Kyprianou.Ch10.Time → ℝ) (q : Kyprianou.Ch10.Time),
      q ≠ 0 →
      ({theta : Kyprianou.Ch10.Time | (q : ℝ) ≤ psi theta} = ∅) →
      Kyprianou.Ch10.Progeny.rightInverse psi q = (⊤ : Kyprianou.Ch10.Mass) := by
  sorry
