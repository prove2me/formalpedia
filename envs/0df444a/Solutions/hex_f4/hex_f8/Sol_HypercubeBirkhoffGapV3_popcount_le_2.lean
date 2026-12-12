-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.popcount_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:33:45.534894+00:00
-- url     : https://prove2.me/submissions/800d50c0-3785-4178-8e1c-0530fb72e2f8

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution (S L : Nat) : popcount S L ≤ L := by
  induction L with
  | zero => simp [popcount]
  | succ L ih =>
    simp only [popcount]
    by_cases h : (S / 2 ^ L) % 2 = 1 <;> simp [h] <;> omega
