-- Prove2me | Theorems.hex_2d.hex_33.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316036_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316036_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:13:35.709837+00:00
-- url     : https://prove2.me/theorems/2d33f122-f10c-43f6-b5fd-3cf35f8d4e23
-- title:
--   Hlawka collision chart 316037, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[19/4,39/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316036_s1 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (39/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, false, false], ![true, false, false]])
    (hprev0 : (0 : ℝ) ≤ ((20583/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(20583/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-559/800 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-559/800 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-7237/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-7237/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((1959/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(1959/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-4353/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(-4353/20000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-21947/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-21947/100000 : ℝ)*X 1 2) := by sorry
