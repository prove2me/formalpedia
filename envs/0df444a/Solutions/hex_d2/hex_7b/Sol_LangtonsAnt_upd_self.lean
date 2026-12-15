-- Prove2me | solution 1 for LangtonsAnt.upd_self
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:07.635093+00:00
-- url     : https://prove2.me/submissions/8c718d86-1ceb-4cb0-bb83-6336795cd736

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox

open LangtonsAnt in
theorem solution (ν : Nat → Nat) (j : Nat) : upd ν j (ν j) = ν := by
  funext i
  show (if i = j then ν j else ν i) = ν i
  by_cases e : i = j
  · rw [if_pos e, e]
  · rw [if_neg e]
