-- Prove2me | Theorems.hex_0b.hex_b0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p008_positive63
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_positive63
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:16:42.008934+00:00
-- url     : https://prove2.me/theorems/0bb02530-a6c5-47d9-9d02-fc3b69df0497
-- title:
--   Hlawka positive chart 63, profile 8, has tails at most two fifths
-- statement:
--   For p in [17/4,69/16], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p008_positive63 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (69/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (distinctOrders 63) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
