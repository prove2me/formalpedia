-- Prove2me | Theorems.hex_3a.hex_95.Thm_HlawkaSchatten_DiagonalCutoff4_collision_c316075_s0
-- name    : HlawkaSchatten.DiagonalCutoff4.collision_c316075_s0
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:16:14.482393+00:00
-- url     : https://prove2.me/theorems/3a95ce5a-8845-430c-a851-792f82a1be17
-- title:
--   Hlawka collision chart 316076, bounded proof step 1
-- statement:
--   For the normalized ordered chart on $[19/4,77/16]$ and the preceding tail-ratio bounds displayed formally, the next displayed tail-ratio bounds hold.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.collision_c316075_s0 (p : ℝ) (hpa : (19/4 : ℝ) ≤ p) (hpb : p ≤ (77/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (177257/100000 : ℝ) (173433/100000 : ℝ) (1587/2000 : ℝ) X ![![0, 1, 2], ![1, 2, 0], ![2, 0, 1]] ![![true, true, true], ![false, false, true], ![true, false, true]]) : (0 : ℝ) ≤ ((66887/100000 : ℝ)*X 1 0+(-1 : ℝ)*X 1 1+(66887/100000 : ℝ)*X 2 0+(-1 : ℝ)*X 2 1) ∧ (0 : ℝ) ≤ ((-4819/6250 : ℝ)*X 0 1+(-1 : ℝ)*X 0 2+(-4819/6250 : ℝ)*X 2 1+(-1 : ℝ)*X 2 2) ∧ (0 : ℝ) ≤ ((-1 : ℝ)*X 0 0+(9167/12500 : ℝ)*X 0 2+(-1 : ℝ)*X 1 0+(9167/12500 : ℝ)*X 1 2) := by sorry
