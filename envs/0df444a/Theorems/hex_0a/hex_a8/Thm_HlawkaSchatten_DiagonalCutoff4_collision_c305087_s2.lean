-- Prove2me | Theorems.hex_0a.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c305087_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c305087_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T20:23:48.597292+00:00
-- url     : https://prove2.me/theorems/0aa8aeae-ea27-4f75-a58a-94e138b7b4f9
-- title:
--   Hlawka collision chart 305088, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[133/32,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c305087_s2 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((83489/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(83489/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((83489/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(83489/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(83489/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(83489/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((36529/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(36529/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((36529/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(36529/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(36529/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(36529/50000 : ℝ)*X 1 2) := by sorry
