-- Prove2me | Theorems.hex_20.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p004_b104
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p004_b104
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:17:12.592119+00:00
-- url     : https://prove2.me/theorems/20716b57-2ea5-48a2-bd43-e3f4d34e4676
-- title:
--   Hlawka repeated profile 4, finite certificate block 105
-- statement:
--   For p in [9/2,37/8], the canonical charts whose indices lie in [312,315) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p004_b104 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (c : Fin 323) (hlo : 312 ≤ c.val) (hhi : c.val < 315)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
