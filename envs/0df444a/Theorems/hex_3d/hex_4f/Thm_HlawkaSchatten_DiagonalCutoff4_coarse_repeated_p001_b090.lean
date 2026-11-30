-- Prove2me | Theorems.hex_3d.hex_4f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p001_b090
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b090
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T16:25:09.908986+00:00
-- url     : https://prove2.me/theorems/3d4f9167-797f-435f-963e-7e8a7a019e93
-- title:
--   Hlawka repeated profile 1, finite certificate block 91
-- statement:
--   For p in [33/8,17/4], the canonical charts whose indices lie in [242,244) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p001_b090 (p : ℝ) (hpa : (33/8 : ℝ) ≤ p) (hpb : p ≤ (17/4 : ℝ))
    (c : Fin 323) (hlo : 242 ≤ c.val) (hhi : c.val < 244)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (18959/12500 : ℝ) (187821/100000 : ℝ) (76617/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
