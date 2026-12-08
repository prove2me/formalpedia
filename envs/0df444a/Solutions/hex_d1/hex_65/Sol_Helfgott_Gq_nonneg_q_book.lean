-- Prove2me | solution 1 for Helfgott.Gq_nonneg_q_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T11:25:33.942495+00:00
-- url     : https://prove2.me/submissions/8c1c297c-27e5-4eeb-932d-84777fbe0b4a

import Mathlib
import Definitions.hex_09.hex_d3.Def_Helfgott_LargeSieveWeights
import Definitions.hex_21.hex_eb.Def_Helfgott_BookConstants
import Definitions.hex_fb.hex_87.Def_Helfgott_LSQQuot
open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius
set_option autoImplicit false
noncomputable section

theorem solution (q : ℕ) (R : ℝ) : 0 ≤ Helfgott.Gq q R := by
  unfold Helfgott.Gq
  exact Finset.sum_nonneg fun r _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
