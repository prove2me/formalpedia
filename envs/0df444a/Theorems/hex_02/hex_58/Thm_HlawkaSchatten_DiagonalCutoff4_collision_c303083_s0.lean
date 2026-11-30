-- Prove2me | Theorems.hex_02.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c303083_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c303083_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:54:53.625304+00:00
-- url     : https://prove2.me/theorems/02586de8-62d3-457a-abac-014f8983e1a6
-- title:
--   Hlawka collision chart 303084, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[131/32,33/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c303083_s0 (p : ℝ) (hpa : (131/32 : ℝ) ≤ p) (hpb : p ≤ (33/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (7521/5000 : ℝ) (91389/50000 : ℝ) (76461/100000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, true, true], ![true, true, true]]) : (0 : ℝ) ≤ ((10173/12500 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(10173/12500 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1103/1250 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(1103/1250 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11401/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11401/12500 : ℝ)*X 1 2) := by sorry
