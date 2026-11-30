-- Prove2me | Theorems.hex_3e.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c310062_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c310062_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:58:39.680623+00:00
-- url     : https://prove2.me/theorems/3e39bd85-87c1-46c0-82d1-a549c4c3f994
-- title:
--   Hlawka collision chart 310063, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[35/8,71/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c310062_s3 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, false]])
    (hprev2 : (0 : ℝ) ≤ ((509/1000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(509/1000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(25651/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(25651/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-4391/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-4391/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((22761/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(22761/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(22817/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(22817/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-12457/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-12457/100000 : ℝ)*X 1 2) := by sorry
