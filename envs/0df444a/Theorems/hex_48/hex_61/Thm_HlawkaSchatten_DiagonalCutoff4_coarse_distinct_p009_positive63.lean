-- Prove2me | Theorems.hex_48.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p009_positive63
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009_positive63
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:40:09.403975+00:00
-- url     : https://prove2.me/theorems/4861ce46-67c7-4181-8edb-c791955e2f2e
-- title:
--   Hlawka positive chart 63, profile 9, has tails at most two fifths
-- statement:
--   For p in [69/16,35/8], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p009_positive63 (p : ℝ) (hpa : (69/16 : ℝ) ≤ p) (hpb : p ≤ (35/8 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (159247/100000 : ℝ) (91323/50000 : ℝ) (77509/100000 : ℝ) X (distinctOrders 63) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
