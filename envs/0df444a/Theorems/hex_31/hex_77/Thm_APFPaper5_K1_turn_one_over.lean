-- Prove2me | Theorems.hex_31.hex_77.Thm_APFPaper5_K1_turn_one_over
-- name    : APFPaper5.K1.turn_one_over
-- status  : Proved
-- author  : @FiniteUniverse
-- created : 2026-11-14T06:29:22.644695+00:00
-- url     : https://prove2.me/theorems/3177fce2-6285-4ba6-a576-d004170c25d9
-- title:
--   Turn one over
-- statement:
--   Choose a finite family of distinct listed B02 distinctions in one context and score the agreement of two potential-state assignments by giving each agreement +1 and each disagreement −1. B02 permits an assignment that reverses one chosen side of the second assignment while preserving its other listed sides. Its signed agreement with the first changes by −2 if the chosen sides agreed and by +2 if they differed. The theorem proves the corresponding single-coordinate identity for arbitrary finite real arrays.
-- source:
--   Sib v44 Theorems/Thm_APFPaper5_K1_oriented_count.lean:75

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace APFPaper5.K1
end APFPaper5.K1
open APFPaper5.K1

theorem APFPaper5.K1.turn_one_over {Rec : Type*} [Fintype Rec] [DecidableEq Rec] (a b : Rec → ℝ) (r0 : Rec) :
    ∑ r, a r * (if r = r0 then -b r else b r) = ∑ r, a r * b r - 2 * (a r0 * b r0) := by sorry
