-- Prove2me | Theorems.hex_09.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301083_s4
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301083_s4
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:43:55.059192+00:00
-- url     : https://prove2.me/theorems/090d9503-98b1-4347-af1a-6b146d4a1067
-- title:
--   Hlawka collision chart 301084, bounded proof step 5
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, no such real triple exists.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301083_s4 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]])
    (hprev3 : (0 : ℝ) ≤ ((5311/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5311/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((24883/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(24883/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(23637/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(23637/100000 : ℝ)*X 1 2)) : False := by sorry
