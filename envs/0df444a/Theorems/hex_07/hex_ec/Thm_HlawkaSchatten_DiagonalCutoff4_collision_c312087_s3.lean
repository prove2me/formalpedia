-- Prove2me | Theorems.hex_07.hex_ec.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312087_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312087_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:24:40.431103+00:00
-- url     : https://prove2.me/theorems/07ecf786-e8f6-43e4-8430-ffb768078e06
-- title:
--   Hlawka collision chart 312088, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312087_s3 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev2 : (0 : ℝ) ≤ ((42213/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42213/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((42213/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(42213/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42213/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(42213/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((14031/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(14031/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((14031/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(14031/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(14031/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(14031/50000 : ℝ)*X 1 2) := by sorry
