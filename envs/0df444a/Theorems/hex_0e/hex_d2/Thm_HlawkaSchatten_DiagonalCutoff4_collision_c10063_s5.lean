-- Prove2me | Theorems.hex_0e.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10063_s5
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10063_s5
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:31:28.706227+00:00
-- url     : https://prove2.me/theorems/0ed211a3-d943-4b40-995a-1982bcb7d3cd
-- title:
--   Hlawka collision chart 10064, bounded proof step 6
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10063_s5 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev4 : (0 : ℝ) ≤ ((9193/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(9193/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(91531/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(91531/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(4417/5000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(4417/5000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((89381/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(89381/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(89167/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(89167/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(85983/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(85983/100000 : ℝ)*X 1 2) := by sorry
