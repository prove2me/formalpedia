-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.popcount_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:30:27.116706+00:00
-- url     : https://prove2.me/submissions/0eb9446e-c24c-49a5-bb90-06c2b4dfd57a

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem solution (S L : Nat) : popcount S L ≤ L := by
  induction L with
  | zero => simp [popcount]
  | succ L ih => simp only [popcount]; split <;> omega

