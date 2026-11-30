-- Prove2me | Theorems.hex_1a.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304080_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304080_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:37:01.467004+00:00
-- url     : https://prove2.me/theorems/1a5aae1b-92eb-4f68-afe7-6a825085bf72
-- title:
--   Hlawka collision chart 304081, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304080_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((45031/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(45031/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((67193/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(67193/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(19439/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(19439/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((38129/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(38129/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((42861/100000 : ℝ)*X 0 1+(1 : ℝ)*X 0 2+(42861/100000 : ℝ)*X 2 1+(1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85221/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85221/100000 : ℝ)*X 1 2) := by sorry
