-- Prove2me | Theorems.hex_0f.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p026_positive87
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p026_positive87
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:55:00.748369+00:00
-- url     : https://prove2.me/theorems/0fc9bc7c-caa2-4489-ab4a-c2687695b1b2
-- title:
--   Hlawka positive chart 87, profile 26, has tails at most two fifths
-- statement:
--   For p in [87/16,89/16], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p026_positive87 (p : ℝ) (hpa : (87/16 : ℝ) ≤ p) (hpb : p ≤ (89/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (41253/20000 : ℝ) (163929/100000 : ℝ) (10213/12500 : ℝ) X (distinctOrders 87) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
