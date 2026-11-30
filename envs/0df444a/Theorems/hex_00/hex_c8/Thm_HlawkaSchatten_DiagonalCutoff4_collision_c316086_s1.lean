-- Prove2me | Theorems.hex_00.hex_c8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316086_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316086_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:16:36.276675+00:00
-- url     : https://prove2.me/theorems/00c82df3-43f5-4da2-b107-394dd0678759
-- title:
--   Hlawka collision chart 316087, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[19/4,77/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316086_s1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((13461/20000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13461/20000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-3931/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-3931/5000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(78813/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(78813/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((4659/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4659/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-2167/5000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-2167/5000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2239/6250 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2239/6250 : ℝ)*X 1 2) := by sorry
