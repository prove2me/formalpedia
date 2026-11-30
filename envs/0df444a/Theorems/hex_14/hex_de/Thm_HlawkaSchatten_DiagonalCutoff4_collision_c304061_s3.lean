-- Prove2me | Theorems.hex_14.hex_de.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c304061_s3
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c304061_s3
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:35:07.438002+00:00
-- url     : https://prove2.me/theorems/14de0d67-b8fa-4988-966c-b4b80fc18f2c
-- title:
--   Hlawka collision chart 304062, bounded proof step 4
-- statement:
--   For the normalized ordered chart on $[33/8,133/32]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c304061_s3 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (133/32 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, true]])
    (hprev2 : (0 : ℝ) ≤ ((91659/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(91659/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(90201/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(90201/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(8911/10000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(8911/10000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((5397/6250 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(5397/6250 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86161/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(86161/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(42117/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(42117/50000 : ℝ)*X 1 2) := by sorry
