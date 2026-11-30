-- Prove2me | Theorems.hex_08.hex_4c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p024_b017
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p024_b017
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:48:07.355665+00:00
-- url     : https://prove2.me/theorems/084c4cd5-d555-4459-8bae-adf0fab279d2
-- title:
--   Hlawka distinct profile 24, finite certificate block 18
-- statement:
--   For p in [21/4,85/16], the canonical charts whose indices lie in [37,38) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p024_b017 (p : ℝ) (hpa : (21/4 : ℝ) ≤ p) (hpb : p ≤ (85/16 : ℝ))
    (c : Fin 88) (hlo : 37 ≤ c.val) (hhi : c.val < 38)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (49571/25000 : ℝ) (83049/50000 : ℝ) (81117/100000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
