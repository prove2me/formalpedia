-- Prove2me | solution 1 for WindTurbineReversalV2.wSum_concat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T20:07:55.349348+00:00
-- url     : https://prove2.me/submissions/a515ebef-1a94-4c81-9c0c-846f708f83f7

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w1 w2 f1 f2 : Nat → Int) (n1 n2 : Nat) :
    wSum (concatSeq w1 w2 n1) (concatSeq f1 f2 n1) (n1 + n2) =
    wSum w1 f1 n1 + wSum w2 f2 n2 := by
  have h1 : ∀ k, k ≤ n1 → wSum (concatSeq w1 w2 n1) (concatSeq f1 f2 n1) k = wSum w1 f1 k := by
    intro k
    induction k with
    | zero => intro _; simp [wSum]
    | succ k ih =>
      intro hk
      simp only [wSum, ih (by omega), concatSeq, if_pos (show k < n1 by omega)]
  induction n2 with
  | zero => simp [wSum, h1 n1 (Nat.le_refl _)]
  | succ n2 ih =>
    rw [← Nat.add_assoc]
    simp only [wSum, ih, concatSeq, if_neg (show ¬ (n1 + n2 < n1) by omega), Nat.add_sub_cancel_left]
    omega
