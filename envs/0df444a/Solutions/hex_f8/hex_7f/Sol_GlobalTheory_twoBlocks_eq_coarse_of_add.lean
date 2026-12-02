-- Prove2me | solution 1 for GlobalTheory.twoBlocks_eq_coarse_of_add
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:21:33.019728+00:00
-- url     : https://prove2.me/submissions/9734d72d-e22a-4842-bfeb-9dd6aa431dcb

import Lean.Elab.Tactic.Omega

set_option autoImplicit false

private def r9d9b_blkIdx : List Nat → Nat → Nat
  | [], _ => 0
  | b :: bs, i => if i < b then 0 else r9d9b_blkIdx bs (i - b) + 1

private def r9d9b_coarse (a : Nat) (bl : List Nat) (i : Nat) : Nat := r9d9b_blkIdx (a :: bl) i

private def r9d9b_blk2 {n : Nat} (r : Nat) (a : Fin n) : Nat := if a.val < r then 0 else 1

theorem solution {n r t : Nat} (hn : n = r + t) :
    (r9d9b_blk2 r : Fin n → Nat) = fun a => r9d9b_coarse r [t] a.val := by
  funext a
  by_cases h : a.val < r
  · simp [r9d9b_blk2, r9d9b_coarse, r9d9b_blkIdx, h]
  · have ht : a.val - r < t := by
      have ha := a.isLt
      omega
    simp [r9d9b_blk2, r9d9b_coarse, r9d9b_blkIdx, h, ht]

#print axioms solution
