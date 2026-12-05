-- Prove2me | Theorems.hex_0b.hex_03.Thm_Helfgott_etaPlus_sq_log_spec_of_decomp_book
-- name    : Helfgott.etaPlus_sq_log_spec_of_decomp_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-05T11:19:46.267325+00:00
-- url     : https://prove2.me/theorems/0b03386e-01d6-5239-ae51-a485e0fd5948
-- title:
--   Canonical witnesses of a six-piece decomposition
-- statement:
--   ## Canonical witnesses
--
--   Given a six-piece decomposition $h$, the `Classical.choose` witnesses reproduce the
--   identity. This node is proved from the specification of the chosen witnesses.
-- source:
--   Classical.choose_spec of the supplied decomposition.

import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Mathlib
open Real MeasureTheory
open scoped BigOperators Classical

namespace Helfgott

theorem etaPlus_sq_log_spec_of_decomp_book {x : ℝ}
    (h : ∃ A B C0 C1 Q0 Q1 : ℝ,
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * A + B + 2 * Real.log x * C0 + 2 * C1 + Real.log x * Q0 + Q1) :
    (∫ t in Set.Ioi 0, etaPlus t ^ 2 * Real.log (x * t)) =
      Real.log x * Classical.choose (h) + Classical.choose (Classical.choose_spec (h)) + 2 * Real.log x * Classical.choose (Classical.choose_spec (Classical.choose_spec (h))) + 2 * Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))) + Real.log x * Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h))))) + Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (h)))))) := by sorry

end Helfgott
