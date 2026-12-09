-- Prove2me | Theorems.hex_42.hex_38.Thm_Noba2021_Bridges_immediateAfterContactPassage
-- name    : Noba2021.Bridges.immediateAfterContactPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:03:08.117185+00:00
-- url     : https://prove2.me/theorems/4238d145-07b0-5ef1-87fe-1bae76ce78ae
-- title:
--   Immediate improvement identifies strict passage at contact
-- statement:
--   An arbitrarily small positive future increment suffices at the contact level.
-- source:
--   Noba (2021), On the optimality of double barrier strategies for Lévy processes: https://arxiv.org/abs/1908.05906.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.immediateAfterContactPassage (Y : ℝ≥0 → ℝ) (s : ℝ≥0) (a : ℝ) (ha : a ≤ Y s)
    (h : firstAbove (fun t (_ : Unit) => Y (s+t)-Y s) 0 () = 0) :
    firstAbove (fun t (_ : Unit) => Y t) a () ≤ (s:WithTop ℝ≥0) := by sorry
