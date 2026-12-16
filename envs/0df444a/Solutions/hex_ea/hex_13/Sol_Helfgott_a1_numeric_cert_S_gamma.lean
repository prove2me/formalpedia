-- Prove2me | solution 1 for Helfgott.a1_numeric_cert_S_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T02:23:56.608586+00:00
-- url     : https://prove2.me/submissions/8ff19c4f-6aa5-4c6b-8029-cf4c96ee1aa1

import Mathlib
import Definitions.hex_a3.hex_36.Def_A1Certs5SGammaPub
open TernaryGoldbach.MinorArcs
open Real
set_option maxHeartbeats 4000000

theorem solution {L : ℝ} (hL : 15.6 ≤ L) :

    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by

  rcases le_or_gt L 16.4 with hp0 | hp0

  · exact a1_piece_0 (by linarith) hp0

  rcases le_or_gt L 17.3 with hp1 | hp1

  · exact a1_piece_1 (by linarith) hp1

  rcases le_or_gt L 18.3 with hp2 | hp2

  · exact a1_piece_2 (by linarith) hp2

  rcases le_or_gt L 19.5 with hp3 | hp3

  · exact a1_piece_3 (by linarith) hp3

  rcases le_or_gt L 21 with hp4 | hp4

  · exact a1_piece_4 (by linarith) hp4

  rcases le_or_gt L 23 with hp5 | hp5

  · exact a1_piece_5 (by linarith) hp5

  rcases le_or_gt L 25.5 with hp6 | hp6

  · exact a1_piece_6 (by linarith) hp6

  rcases le_or_gt L 29 with hp7 | hp7

  · exact a1_piece_7 (by linarith) hp7

  rcases le_or_gt L 34 with hp8 | hp8

  · exact a1_piece_8 (by linarith) hp8

  rcases le_or_gt L 41 with hp9 | hp9

  · exact a1_piece_9 (by linarith) hp9

  rcases le_or_gt L 52 with hp10 | hp10

  · exact a1_piece_10 (by linarith) hp10

  rcases le_or_gt L 70 with hp11 | hp11

  · exact a1_piece_11 (by linarith) hp11

  exact a1_piece_asym (by linarith)
