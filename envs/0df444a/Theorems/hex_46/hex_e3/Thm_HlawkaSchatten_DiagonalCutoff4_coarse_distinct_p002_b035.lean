-- Prove2me | Theorems.hex_46.hex_e3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p002_b035
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p002_b035
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T15:13:33.153049+00:00
-- url     : https://prove2.me/theorems/46e3388d-c622-4fe0-aaf1-74f09c0f7f93
-- title:
--   Hlawka distinct profile 2, finite certificate block 36
-- statement:
--   For p in [65/16,131/32], the canonical charts whose indices lie in [81,85) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p002_b035 (p : ℝ) (hpa : (65/16 : ℝ) ≤ p) (hpb : p ≤ (131/32 : ℝ))
    (c : Fin 88) (hlo : 81 ≤ c.val) (hhi : c.val < 85)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (14917/10000 : ℝ) (36753/20000 : ℝ) (4769/6250 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
