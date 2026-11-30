-- Prove2me | Theorems.hex_31.hex_50.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306075_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306075_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:39:12.682449+00:00
-- url     : https://prove2.me/theorems/3150f5b4-38d5-4af7-b920-8f740ad2dd3d
-- title:
--   Hlawka collision chart 306076, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306075_s1 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((81167/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81167/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-93019/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-93019/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86441/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(86441/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((59909/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(59909/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-81471/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-81471/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(6263/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(6263/10000 : ℝ)*X 1 2) := by sorry
