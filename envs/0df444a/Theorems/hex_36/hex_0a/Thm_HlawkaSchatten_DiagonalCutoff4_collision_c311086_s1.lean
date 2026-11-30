-- Prove2me | Theorems.hex_36.hex_0a.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c311086_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c311086_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:09:02.866278+00:00
-- url     : https://prove2.me/theorems/360ae3f7-c2f1-4a5d-9d4b-fe5d810d8407
-- title:
--   Hlawka collision chart 311087, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[71/16,9/2]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c311086_s1 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![true, false, true], ![true, false, true]])
    (hprev0 : (0 : ℝ) ≤ ((39223/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39223/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-87311/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-87311/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(17383/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(17383/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((49129/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(49129/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-71403/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-71403/100000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(68943/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(68943/100000 : ℝ)*X 1 2) := by sorry
