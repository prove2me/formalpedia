-- Prove2me | solution 1 for Helfgott.Phi2_anti_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T11:25:33.527487+00:00
-- url     : https://prove2.me/submissions/b47d50b1-562d-4e35-adb7-dfbb4c08e85f

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius
set_option autoImplicit false
noncomputable section

theorem solution (q n : ℕ) {L L' : ℝ} (h : L ≤ L') : Helfgott.Phi2 q n L' ≤ Helfgott.Phi2 q n L := by
  unfold Helfgott.Phi2
  linarith
