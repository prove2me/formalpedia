-- Prove2me | Theorems.hex_10.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b003
-- name    : HlawkaSchatten.DiagonalCutoff4.wide_coarse_distinct_p019_b003
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-29T00:34:49.108583+00:00
-- url     : https://prove2.me/theorems/10874ddb-bde2-4ee4-ae41-f76b36c94fc9
-- title:
--   Hlawka reusable ordered-chart block 8–9 for 79/16 ≤ p ≤ 81/16
-- statement:
--   For p in [79/16,81/16], the displayed normalized parameters exclude each canonical chart with index c in [8,10). Indices 63 and 87, when present, are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.wide_coarse_distinct_p019_b003 (p : ℝ) (hpa : (79/16 : ℝ) ≤ p) (hpb : p ≤ (81/16 : ℝ))
    (c : Fin 88) (hlo : 8 ≤ c.val) (hhi : c.val < 10)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
