-- Prove2me | solution 2 for CernyMarkovCore.pairwise_adjacent_cerny_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:40:13.120131+00:00
-- url     : https://prove2.me/submissions/9f57cb2d-8109-4b8d-8860-e7df38eca4f9

import Mathlib.Tactic
import Definitions.hex_60.hex_d5.Def_CernyMarkovCore_93YRKE

open CernyMarkovCore

theorem solution (n : Int) :
    cernyFullNum6 n 1 2 - binom3x6 n * 2 * 2 = 6 * (n - 1) * (n - 1) := by
  unfold cernyFullNum6 binom3x6 binom2x2; ring
