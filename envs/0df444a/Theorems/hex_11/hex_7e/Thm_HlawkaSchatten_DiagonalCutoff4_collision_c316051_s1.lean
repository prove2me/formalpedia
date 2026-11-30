-- Prove2me | Theorems.hex_11.hex_7e.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316051_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316051_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:14:18.561918+00:00
-- url     : https://prove2.me/theorems/117ec48e-c5cf-449d-a533-5d1e8413989f
-- title:
--   Hlawka collision chart 316052, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[19/4,39/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316051_s1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((4581/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4581/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2268/3125 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2268/3125 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(34041/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(34041/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((559/2000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(559/2000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(3487/12500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(3487/12500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(1107/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(1107/50000 : ℝ)*X 1 2) := by sorry
