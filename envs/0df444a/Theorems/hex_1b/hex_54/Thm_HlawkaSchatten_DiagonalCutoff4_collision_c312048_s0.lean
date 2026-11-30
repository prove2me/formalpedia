-- Prove2me | Theorems.hex_1b.hex_54.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c312048_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c312048_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:18:55.291393+00:00
-- url     : https://prove2.me/theorems/1b544f9b-eddf-44b9-aed0-a15d6b47e9f5
-- title:
--   Hlawka collision chart 312049, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[9/2,37/8]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c312048_s0 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, false], ![false, false, false]]) : (0 : ℝ) ≤ ((39163/50000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(39163/50000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(78179/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(78179/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((1 : ℝ)*X 0 0+(-12167/50000 : ℝ)*X 0 2+(1 : ℝ)*X 1 0+(-12167/50000 : ℝ)*X 1 2) := by sorry
