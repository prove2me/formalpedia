-- Prove2me | Theorems.hex_08.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c314061_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c314061_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:01:18.557993+00:00
-- url     : https://prove2.me/theorems/08b99b76-5923-4c8a-a85a-e27d62fa15b6
-- title:
--   Hlawka collision chart 314062, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[37/8,75/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c314061_s0 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]]) : (0 : ℝ) ≤ ((5173/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5173/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(81341/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(81341/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(15663/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(15663/20000 : ℝ)*X 1 2) := by sorry
