-- Prove2me | Theorems.hex_2c.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308087_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308087_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:26:21.683998+00:00
-- url     : https://prove2.me/theorems/2c8b6276-86c7-4d2a-96f5-397eaff4e540
-- title:
--   Hlawka collision chart 308088, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308087_s0 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]]) : (0 : ℝ) ≤ ((44731/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(44731/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((44731/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(44731/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44731/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(44731/50000 : ℝ)*X 1 2) := by sorry
