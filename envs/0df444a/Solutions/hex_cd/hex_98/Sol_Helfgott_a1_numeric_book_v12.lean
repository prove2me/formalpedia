-- Prove2me | solution 1 for Helfgott.a1_numeric_book_v12
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T23:30:12.177348+00:00
-- url     : https://prove2.me/submissions/95b34ae6-b017-4385-8cf5-023edef24724

import Mathlib
import Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12
import Theorems.hex_53.hex_57.Thm_Helfgott_a1_piece_0_book_v12
import Theorems.hex_16.hex_6c.Thm_Helfgott_a1_piece_1_book_v12
import Theorems.hex_68.hex_bc.Thm_Helfgott_a1_piece_2_book_v12
import Theorems.hex_fb.hex_e1.Thm_Helfgott_a1_piece_3_book_v12
import Theorems.hex_79.hex_1d.Thm_Helfgott_a1_piece_4_book_v12
import Theorems.hex_7e.hex_f6.Thm_Helfgott_a1_piece_5_book_v12
import Theorems.hex_83.hex_11.Thm_Helfgott_a1_piece_6_book_v12
import Theorems.hex_02.hex_66.Thm_Helfgott_a1_piece_7_book_v12

open TernaryGoldbach.MinorArcs
open Real

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by
  by_cases h0 : L ≤ 16.4
  · exact Helfgott.a1_piece_0_book_v12 hL h0
  by_cases h1 : L ≤ 17.3
  · exact Helfgott.a1_piece_1_book_v12 (by linarith) h1
  by_cases h2 : L ≤ 18.3
  · exact Helfgott.a1_piece_2_book_v12 (by linarith) h2
  by_cases h3 : L ≤ 19.5
  · exact Helfgott.a1_piece_3_book_v12 (by linarith) h3
  by_cases h4 : L ≤ 21
  · exact Helfgott.a1_piece_4_book_v12 (by linarith) h4
  by_cases h5 : L ≤ 23
  · exact Helfgott.a1_piece_5_book_v12 (by linarith) h5
  by_cases h6 : L ≤ 25.5
  · exact Helfgott.a1_piece_6_book_v12 (by linarith) h6
  by_cases h7 : L ≤ 29
  · exact Helfgott.a1_piece_7_book_v12 (by linarith) h7
  · exact Helfgott.a1_tail_29_v12 (by linarith)
