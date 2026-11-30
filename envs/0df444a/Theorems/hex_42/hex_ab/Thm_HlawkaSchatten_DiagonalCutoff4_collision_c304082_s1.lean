-- Prove2me | Theorems.hex_42.hex_ab.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304082_s1
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304082_s1
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:37:09.398397+00:00
-- url     : https://prove2.me/theorems/42ab0454-ce29-4656-b25b-2d174d0aeb01
-- title:
--   Hlawka collision chart 304083, bounded proof step 2
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304082_s1 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![false, true, true]])
    (hprev0 : (0 : ℝ) ≤ ((85601/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(85601/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((19439/20000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(19439/20000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(21989/25000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(21989/25000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((71151/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(71151/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((42361/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(42361/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(71811/100000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(71811/100000 : ℝ)*X 1 2) := by sorry
