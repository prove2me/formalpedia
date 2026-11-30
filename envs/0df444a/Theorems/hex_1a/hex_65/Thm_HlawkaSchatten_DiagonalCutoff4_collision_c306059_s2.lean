-- Prove2me | Theorems.hex_1a.hex_65.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c306059_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c306059_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:37:06.542703+00:00
-- url     : https://prove2.me/theorems/1a656171-85cc-4a43-adfd-607c6b522564
-- title:
--   Hlawka collision chart 306060, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[67/16,135/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c306059_s2 (p : ℝ) (hpa : (67/16 : ℝ) ≤ p) (hpb : p ≤ (135/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (77093/50000 : ℝ) (92997/50000 : ℝ) (38461/50000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![false, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((4463/5000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(4463/5000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8921/10000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(8921/10000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(9487/12500 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(9487/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((40357/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(40357/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(79827/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(79827/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(11929/20000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(11929/20000 : ℝ)*X 1 2) := by sorry
