-- Prove2me | Theorems.hex_46.hex_bb.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c305055_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c305055_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:55:48.292749+00:00
-- url     : https://prove2.me/theorems/46bb82e3-f042-4a2e-b6e0-67ccf89dadf4
-- title:
--   Hlawka collision chart 305056, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[133/32,67/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c305055_s2 (p : ℝ) (hpa : (133/32 : ℝ) ≤ p) (hpb : p ≤ (67/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (4779/3125 : ℝ) (93447/50000 : ℝ) (76771/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((22639/25000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(22639/25000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90241/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(90241/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(44901/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(44901/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((42589/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(42589/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(21009/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(21009/25000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(84249/100000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(84249/100000 : ℝ)*X 1 2) := by sorry
