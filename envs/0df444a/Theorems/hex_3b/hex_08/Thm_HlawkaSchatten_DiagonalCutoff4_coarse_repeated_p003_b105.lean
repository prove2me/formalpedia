-- Prove2me | Theorems.hex_3b.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p003_b105
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b105
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:55:01.6803+00:00
-- url     : https://prove2.me/theorems/3b08a54c-250a-4516-afd3-e05b3960ab01
-- title:
--   Hlawka repeated profile 3, finite certificate block 106
-- statement:
--   For p in [35/8,9/2], the canonical charts whose indices lie in [315,318) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p003_b105 (p : ℝ) (hpa : (35/8 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ))
    (c : Fin 323) (hlo : 315 ≤ c.val) (hhi : c.val < 318)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (161793/100000 : ℝ) (18111/10000 : ℝ) (2431/3125 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
