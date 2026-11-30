-- Prove2me | Theorems.hex_12.hex_3c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p001_positive87
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_positive87
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T14:22:53.516805+00:00
-- url     : https://prove2.me/theorems/123cb2e0-4a7d-4131-b85e-0b39f5ca9e22
-- title:
--   Hlawka positive chart 87, profile 1, has tails at most two fifths
-- statement:
--   For p in [129/32,65/16], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p001_positive87 (p : ℝ) (hpa : (129/32 : ℝ) ≤ p) (hpb : p ≤ (65/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (36981/25000 : ℝ) (92391/50000 : ℝ) (4759/6250 : ℝ) X (distinctOrders 87) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
