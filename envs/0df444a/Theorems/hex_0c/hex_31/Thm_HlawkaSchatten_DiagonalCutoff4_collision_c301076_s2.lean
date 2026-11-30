-- Prove2me | Theorems.hex_0c.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c301076_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c301076_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:41:21.140228+00:00
-- url     : https://prove2.me/theorems/0c315b4e-8f0a-4858-bb0b-d0fca8034cc8
-- title:
--   Hlawka collision chart 301077, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[129/32,65/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c301076_s2 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, true, true]])
    (hprev1 : (0 : ℝ) ≤ ((81903/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(81903/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-44389/50000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-44389/50000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(11329/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(11329/12500 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((67487/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(67487/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-18413/25000 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-18413/25000 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(2361/3125 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(2361/3125 : ℝ)*X 1 2) := by sorry
