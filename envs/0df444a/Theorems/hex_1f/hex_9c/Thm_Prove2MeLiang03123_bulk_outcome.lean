-- Prove2me | Theorems.hex_1f.hex_9c.Thm_Prove2MeLiang03123_bulk_outcome
-- name    : Prove2MeLiang03123.bulk_outcome
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T07:49:43.904527+00:00
-- url     : https://prove2.me/theorems/1f9c58da-fa96-55d4-8fe5-0c2c766c64b9
-- title:
--   Bulk losing positions in the four-heap slice
-- statement:
--   For m=min(x,y)≥13 and d=max(x,y)−m, the player to move loses exactly when d>0 and the residue-pair rule holds. When d≡0,1,2,3,4,5,6 modulo seven the respective allowed residues of m are {1}, {5}, {0,1}, {3,4}, empty, {2,3,6}, empty. [Original source](https://arxiv.org/pdf/2611.29198#page=13) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-03123-slice/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/liang-03123-slice/AUDIT.md)
-- source:
--   Kai Liang, Open Problem 6.2, https://arxiv.org/pdf/2611.29198#page=13

import Definitions.hex_30.hex_88.Def_Prove2MeLiang03123

open Prove2MeLiang03123

open scoped BigOperators

theorem Prove2MeLiang03123.bulk_outcome (x y : ℕ) (hm : 13 ≤ min x y) :
    ¬ winning [1,2,x,y] ↔
      0 < max x y-min x y ∧ LosesPair (min x y) (max x y-min x y) := by sorry
