-- Prove2me | Theorems.hex_2f.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c314049_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c314049_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T23:59:43.589812+00:00
-- url     : https://prove2.me/theorems/2ffaf6fa-99f5-434e-ac97-37529e88f2ff
-- title:
--   Hlawka collision chart 314050, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[37/8,19/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c314049_s0 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (19/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, true]]) : (0 : ℝ) ≤ ((75257/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(75257/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75263/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75263/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(4373/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(4373/25000 : ℝ)*X 1 2) := by sorry
