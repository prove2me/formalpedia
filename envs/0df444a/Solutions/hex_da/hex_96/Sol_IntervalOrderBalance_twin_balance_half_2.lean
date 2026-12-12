-- Prove2me | solution 2 for IntervalOrderBalance.twin_balance_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:26:52.179232+00:00
-- url     : https://prove2.me/submissions/d21c11da-8c8b-4848-88f5-f388efb21a01

import Mathlib.Tactic.Linarith

theorem solution (e_xy e_yx : Nat) (hsym : e_xy = e_yx) :
    3 * e_xy ≥ e_xy + e_yx ∧ 2 * e_xy = e_xy + e_yx := by
  subst hsym
  omega
