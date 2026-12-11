-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.ladderAdj_dx_le_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:23:59.838249+00:00
-- url     : https://prove2.me/submissions/f4d7775f-e4e1-418c-8476-689799ccf102

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx : Nat) (p q : Nat × Nat) (h : ladderAdj Lx p q) :
    q.1 ≤ p.1 + 1 ∧ p.1 ≤ q.1 + 1 := by
  unfold ladderAdj at h
  omega
