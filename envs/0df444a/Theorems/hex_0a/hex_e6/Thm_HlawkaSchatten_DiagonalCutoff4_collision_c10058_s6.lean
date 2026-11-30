-- Prove2me | Theorems.hex_0a.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10058_s6
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10058_s6
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:25:46.291112+00:00
-- url     : https://prove2.me/theorems/0ae6dfea-2f35-4cf4-8ee9-2edec48be0de
-- title:
--   Hlawka collision chart 10059, bounded proof step 7
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10058_s6 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, false]])
    (hprev5 : (0 : ℝ) ≤ ((13857/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(13857/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1237/2500 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(1237/2500 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-11573/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-11573/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((27413/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(27413/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13463/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(13463/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-5659/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-5659/100000 : ℝ)*X 1 2) := by sorry
