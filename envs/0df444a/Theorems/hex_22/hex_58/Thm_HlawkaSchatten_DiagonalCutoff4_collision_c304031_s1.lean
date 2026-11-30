-- Prove2me | Theorems.hex_22.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304031_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304031_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:28:47.438891+00:00
-- url     : https://prove2.me/theorems/2258b59d-f302-44ce-9e76-7fa2b311fb32
-- title:
--   Hlawka collision chart 304032, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[33/8,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304031_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((10707/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10707/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(85519/100000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(85519/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(48273/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(48273/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1483/2000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1483/2000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(54357/100000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(54357/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4209/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4209/5000 : ℝ)*X 1 2) := by sorry
