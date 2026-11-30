-- Prove2me | Theorems.hex_32.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p010_positive63
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p010_positive63
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:52:00.937251+00:00
-- url     : https://prove2.me/theorems/3253b2fb-399b-4f09-b3ff-dac00c1ca828
-- title:
--   Hlawka positive chart 63, profile 10, has tails at most two fifths
-- statement:
--   For p in [35/8,71/16], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p010_positive63 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (distinctOrders 63) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
