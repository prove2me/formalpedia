-- Prove2me | Theorems.hex_2d.hex_ef.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c10015_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c10015_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T12:08:02.850385+00:00
-- url     : https://prove2.me/theorems/2defb49d-ea03-47f9-893b-6b7956c36101
-- title:
--   Hlawka collision chart 10016, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[4,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c10015_s1 (p : ℝ) (hpa : (4 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (3667/2500 : ℝ) (37167/20000 : ℝ) (37991/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((10911/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10911/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-42601/50000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(-42601/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2081/2500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2081/2500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((64947/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(64947/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-13811/25000 : ℝ)*X 0 1+(1 : ℝ)*X 2 0+(-13811/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1674/3125 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1674/3125 : ℝ)*X 1 2) := by sorry
