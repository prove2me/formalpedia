-- Prove2me | Theorems.hex_24.hex_4c.Thm_MindUpload_RankRepair_exactTwoFirstFinishersRepair
-- name    : MindUpload.RankRepair.exactTwoFirstFinishersRepair
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T20:35:49.239989+00:00
-- url     : https://prove2.me/theorems/244c19a1-316f-5d87-bc07-c6594d4bf341
-- title:
--   Exact timestamp correction budget for a designated pair of first finishers
-- statement:
--   A synthetic distributed replay records completion times for four identified workers and tests whether a designated pair could have finished before the other two. Sort the original times within the designated pair as $a\le b$ and within the other pair as $c\le d$. The corrected times are integers. Demand that each designated time precede each other time by at least an integer gap $h\ge0$, with equality allowed at the gap threshold. No ordering within a pair is imposed after correction.
--
--   An audit budget $K$ bounds the sum of the four absolute timestamp corrections. Prove that the required ordering has a correction of cost at most $K$ exactly when
--   $$K\ge\max(0, b+h-c, a+b+2h-c-d).$$
--   The two nonzero candidates reflect a single crossing constraint and a combined constraint. For example with $a=b=5$, $c=d=2$ and $h=1$, each single crossing can be repaired for four ticks in isolation, but enforcing all crossings costs eight ticks. This is a sensitivity check for an explicitly hypothetical aggregate correction budget, not a clock model or proof of actual completion order.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Tactic.Ring

namespace MindUpload.RankRepair

theorem exactTwoFirstFinishersRepair
    (a b c d h K : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    let C : ℤ → ℤ := fun r => max r (-r)
    (∃ w x y z : ℤ, w+h ≤ y ∧ w+h ≤ z ∧ x+h ≤ y ∧ x+h ≤ z ∧
      C (w-a)+C (x-b)+C (y-c)+C (z-d) ≤ K) ↔
    max 0 (max (b+h-c) (a+b+2*h-c-d)) ≤ K := by sorry

end MindUpload.RankRepair
