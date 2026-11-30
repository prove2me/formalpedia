-- Prove2me | Theorems.hex_12.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b127
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b127
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:27:12.875678+00:00
-- url     : https://prove2.me/theorems/123e4dd5-0bd0-4a25-ad2b-9c55470e4a1e
-- title:
--   Hlawka repeated profile 1, finite certificate block 128
-- statement:
--   For p in [33/8,17/4], the canonical charts whose indices lie in [315,317) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b127 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 323) (hlo : 315 ≤ c.val) (hhi : c.val < 317)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
