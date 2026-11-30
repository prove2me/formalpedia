-- Prove2me | Theorems.hex_28.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c302015_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c302015_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:15:20.830581+00:00
-- url     : https://prove2.me/theorems/28b0c832-b3d0-4556-9ecd-33986d1a7f57
-- title:
--   Hlawka collision chart 302016, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[65/16,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c302015_s1 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((10677/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10677/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-20497/25000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(-20497/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(40399/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(40399/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((53997/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(53997/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-41797/100000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(-41797/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(20741/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(20741/50000 : ℝ)*X 1 2) := by sorry
