-- Prove2me | Theorems.hex_36.hex_4b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c308054_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c308054_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:22:37.734442+00:00
-- url     : https://prove2.me/theorems/364bac73-4e0a-4b6b-96ef-e15b7f40fb90
-- title:
--   Hlawka collision chart 308055, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[17/4,69/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c308054_s1 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, false]])
    (hprev0 : (0 : ℝ) ≤ ((11281/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(11281/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(46183/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(46183/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-16429/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-16429/20000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((77337/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(77337/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(82057/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(82057/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-67921/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-67921/100000 : ℝ)*X 1 2) := by sorry
