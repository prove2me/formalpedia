-- Prove2me | Theorems.hex_13.hex_fd.Thm_Helfgott_etaTwo_second_case_norm_S_le_parts_book_gamma
-- name    : Helfgott.etaTwo_second_case_norm_S_le_parts_book_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T00:38:38.683882+00:00
-- url     : https://prove2.me/theorems/13fd9d80-0943-5e4a-b0be-efda36b418fe
-- title:
--   [H,(3.11)] Vaughan split: $|S_{\eta_2}|\le|S_{I,\log}|+|S_{I'}|+|S_{II}|+3\log x$ (true-gamma clone)
-- statement:
--   True-Euler-constant gamma-safe clone of Helfgott.etaTwo_second_case_norm_S_le_parts_book. The statement is unchanged modulo the gamma numerical module.
-- source:
--   Automated true-gamma clone of Helfgott.etaTwo_second_case_norm_S_le_parts_book

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
open MeasureTheory
open Real
open scoped BigOperators Classical

namespace Helfgott

theorem etaTwo_second_case_norm_S_le_parts_book_gamma (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ)
    (hx : 1 ≤ x) (hV : (V : ℝ) ≤ x / 4) :
    ‖coordinatedExpSum etaTwo x α‖ ≤
      ‖typeILog α x (U : ℝ)‖ + ‖typeI2 α x (U : ℝ) (V : ℝ)‖ + ‖typeII α x U V‖ +
        3 * Real.log x := by sorry

end Helfgott
