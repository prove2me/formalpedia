-- Prove2me | Theorems.hex_2f.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303055_s7
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c303055_s7
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:53:32.222458+00:00
-- url     : https://prove2.me/theorems/2fbba46d-8e35-4564-8773-22117b582161
-- title:
--   Hlawka collision chart 303056, bounded proof step 8
-- statement:
--   For the normalized ordered chart on $[131/32,33/8]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c303055_s7 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev6 : (0 : ℝ) ≤ ((357/1250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(357/1250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2939/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(2939/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(1159/4000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(1159/4000 : ℝ)*X 1 2)) : False := by sorry
