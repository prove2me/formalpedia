-- Prove2me | Theorems.hex_09.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p018_positive63
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p018_positive63
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:26:45.158953+00:00
-- url     : https://prove2.me/theorems/09087cd9-97bd-4294-b46e-08155ef9e5c8
-- title:
--   Hlawka positive chart 63, profile 18, has tails at most two fifths
-- statement:
--   For p in [39/8,79/16], the displayed canonical positive ordered chart has every off-main pair coordinate bounded by two fifths of its main coordinate.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p018_positive63 (p : ℝ) (hpa : (39/8 : ℝ) ≤ p) (hpb : p ≤ (79/16 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (7299/4000 : ℝ) (34269/20000 : ℝ) (39911/50000 : ℝ) X (distinctOrders 63) (fun _ _ => true)) :
    ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by sorry
