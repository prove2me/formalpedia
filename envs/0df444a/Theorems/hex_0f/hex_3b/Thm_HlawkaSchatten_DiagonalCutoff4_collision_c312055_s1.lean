-- Prove2me | Theorems.hex_0f.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312055_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312055_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:22:19.463288+00:00
-- url     : https://prove2.me/theorems/0f3b71ae-4666-4cca-9129-0cccb262f097
-- title:
--   Hlawka collision chart 312056, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[9/2,73/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312055_s1 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (73/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((10693/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10693/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(83709/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(83709/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(84141/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(84141/100000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((69521/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(69521/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(33723/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(33723/50000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(13743/20000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(13743/20000 : ℝ)*X 1 2) := by sorry
