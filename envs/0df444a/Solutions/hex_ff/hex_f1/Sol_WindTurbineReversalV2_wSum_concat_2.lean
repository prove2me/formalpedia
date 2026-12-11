-- Prove2me | solution 2 for WindTurbineReversalV2.wSum_concat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:23:36.469008+00:00
-- url     : https://prove2.me/submissions/9f230511-e34c-444d-9d87-454347974c89

import Definitions.hex_ba.hex_35.Def_WindTurbineReversalV2_8K2RSY

open WindTurbineReversalV2

theorem solution (w1 w2 f1 f2 : Nat → Int) (n1 n2 : Nat) :
    wSum (concatSeq w1 w2 n1) (concatSeq f1 f2 n1) (n1 + n2) =
    wSum w1 f1 n1 + wSum w2 f2 n2 := by
  induction n2 with
  | zero =>
    simp only [Nat.add_zero, wSum, Int.add_zero]
    have haux : ∀ m, m ≤ n1 → wSum (concatSeq w1 w2 n1) (concatSeq f1 f2 n1) m = wSum w1 f1 m := by
      intro m hm
      induction m with
      | zero => simp [wSum]
      | succ m ih =>
        simp only [wSum, concatSeq, ih (by omega)]
        have hlt : m < n1 := by omega
        simp [hlt]
    exact haux n1 (Nat.le_refl n1)
  | succ n2 ih =>
    have hidx : n1 + (n2 + 1) = (n1 + n2) + 1 := by omega
    rw [hidx]
    simp only [wSum, ih, concatSeq]
    have hnot : ¬ (n1 + n2 < n1) := by omega
    have hsub : n1 + n2 - n1 = n2 := by omega
    simp only [hnot, ↓reduceIte, hsub]
    omega
