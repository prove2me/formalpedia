-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm1_block_tree_order_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:47:28.386711+00:00
-- url     : https://prove2.me/submissions/c2a07956-2e18-4bfd-be61-d429fed30358

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (bs1 bs2 : List Nat) :
    blockTreeOrder (bs1 ++ bs2) + 1 = blockTreeOrder bs1 + blockTreeOrder bs2 := by
  induction bs1 with
  | nil =>
    simp only [List.nil_append, blockTreeOrder]
    omega
  | cons m tl ih =>
    simp only [List.cons_append, blockTreeOrder]
    omega
