-- Prove2me | Theorems.hex_00.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p010_b024
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p010_b024
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:51:34.664439+00:00
-- url     : https://prove2.me/theorems/0084db30-6d6e-4f99-9d4b-893ce20bf21e
-- title:
--   Hlawka distinct profile 10, finite certificate block 25
-- statement:
--   For p in [35/8,71/16], the canonical charts whose indices lie in [43,44) are excluded under the displayed normalized parameters. The two positive indices 63 and 87 are excepted.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p010_b024 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (71/16 : ℝ))
    (c : Fin 88) (hlo : 43 ≤ c.val) (hhi : c.val < 44)
    (hn63 : c ≠ 63) (hn87 : c ≠ 87)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (distinctOrders c) (distinctSigns c)) : False := by sorry
