-- Prove2me | Theorems.hex_05.hex_7d.Thm_TernaryGoldbach_MinorArcs_typeII_b_clean2
-- name    : TernaryGoldbach.MinorArcs.typeII_b_clean2
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T12:21:41.132514+00:00
-- url     : https://prove2.me/theorems/057dbb8b-de47-5482-aea5-b9969d2fb02a
-- title:
--   b clean2
-- statement:
--   b clean via clean 641.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_30.hex_c0.Def_ABCleanBridgeV8
import Theorems.hex_f1.hex_0e.Thm_TernaryGoldbach_MinorArcs_typeII_641_book_probe_clean
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace TernaryGoldbach.MinorArcs
theorem typeII_b_clean2 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq : (q : ℝ) ≤ T / 6) (hδ8 : 8 < |δ|) (hδq : 8 * (T / 6) < |δ| * q) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      (√(12 * a1F0 (Real.log T) * bX0 (Real.log T) * bB0 (Real.log T)) + bSEC (Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
