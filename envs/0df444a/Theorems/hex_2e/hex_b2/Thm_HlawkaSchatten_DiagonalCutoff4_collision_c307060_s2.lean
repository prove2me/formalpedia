-- Prove2me | Theorems.hex_2e.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c307060_s2
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c307060_s2
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:02:25.408997+00:00
-- url     : https://prove2.me/theorems/2eb2c780-6234-4038-8aa9-b5ce4280e000
-- title:
--   Hlawka collision chart 307061, bounded proof step 3
-- statement:
--   For the normalized ordered chart on $[135/32,17/4]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c307060_s2 (p : ℝ) (hpa : (135/32 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (19431/12500 : ℝ) (92559/50000 : ℝ) (4817/6250 : ℝ) X ![![0, 1, 2], ![1, 0, 2], ![2, 0, 1]] ![![true, true, true], ![true, true, true], ![true, false, false]])
    (hprev1 : (0 : ℝ) ≤ ((8627/10000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(8627/10000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(86771/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(86771/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-38659/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-38659/50000 : ℝ)*X 1 2)) : (0 : ℝ) ≤ ((74127/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(74127/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(75413/100000 : ℝ)*X 0 1+(-1 : ℝ)*X 2 0+(75413/100000 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(-31367/50000 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(-31367/50000 : ℝ)*X 1 2) := by sorry
