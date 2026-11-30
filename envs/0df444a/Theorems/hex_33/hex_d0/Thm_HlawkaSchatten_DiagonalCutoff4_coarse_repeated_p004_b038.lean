-- Prove2me | Theorems.hex_33.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_repeated_p004_b038
-- name    : HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p004_b038
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T22:14:50.33634+00:00
-- url     : https://prove2.me/theorems/33d0809f-8fe8-4276-ae17-6d0aaec83eec
-- title:
--   Hlawka repeated profile 4, finite certificate block 39
-- statement:
--   For p in [9/2,37/8], the canonical charts whose indices lie in [114,117) are excluded under the displayed normalized parameters.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.coarse_repeated_p004_b038 (p : ℝ) (hpa : (9/2 : ℝ) ≤ p) (hpb : p ≤ (37/8 : ℝ))
    (c : Fin 323) (hlo : 114 ≤ c.val) (hhi : c.val < 117)
    (X : Fin 3 → Fin 3 → ℝ) (hX : OrderedChart p (166913/100000 : ℝ) (178281/100000 : ℝ) (78337/100000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
