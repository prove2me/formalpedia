-- Prove2me | Theorems.hex_00.hex_4f.Thm_Helfgott_a1_tail_29_v12
-- name    : Helfgott.a1_tail_29_v12
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T22:50:29.40293+00:00
-- url     : https://prove2.me/theorems/004f99b4-041f-59f9-a0d5-4ba94fc81e6d
-- title:
--   Uniform V12 case-(a1) estimate for $L \ge 29$
-- statement:
--   For every real number $L \ge 29$, the V12 case-(a1) quantities satisfy
--
--   $$
--   \sqrt{12\,\mathrm{a1F0}(L)\,\mathrm{a1X0}(L)\,\mathrm{a1B0}(L)}
--    + \mathrm{a1SEC}(L) \le 1.413\,L\sqrt L.
--   $$
--
--   This uniform estimate strengthens the four separate V12 bounds on $29\le L\le34$, $34\le L\le41$, $41\le L\le52$, and $52\le L\le70$. It packages their common majorization argument into one reusable result about the same minor-arc quantities.
-- source:
--   https://github.com/calr3/ternary-goldbach; uniform strengthening of the existing V12 targets Helfgott.a1_piece_8_book_v12 through Helfgott.a1_piece_11_book_v12, using the unchanged ABCleanBridgeV12 definitions.

import Mathlib
import Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
open TernaryGoldbach.MinorArcs
open Real

namespace Helfgott

theorem a1_tail_29_v12 {L : ℝ} (hL : (29 : ℝ) ≤ L) :
    √(12 * a1F0 L * a1X0 L * a1B0 L) + a1SEC L ≤ 1.413 * (L * √L) := by sorry

end Helfgott
