-- Prove2me | Theorems.hex_3b.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_cover_generic_s40
-- name    : HlawkaSchatten.DiagonalCutoff4.distinct_cover_generic_s40
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T13:25:09.711998+00:00
-- url     : https://prove2.me/theorems/3b3f6191-f323-46a6-994c-ad5d16d577db
-- title:
--   Distinct Hlawka coordinate chart cover, sign group 41
-- statement:
--   For arbitrary real parameters p, k, A and d, excluding every canonical chart in the indicated finite table excludes the displayed sign group. All eight possible tail orders are covered. No numerical feasibility assertion is assumed beyond the explicit chart-exclusion premises.
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4

theorem HlawkaSchatten.DiagonalCutoff4.distinct_cover_generic_s40 (p k A d : ℝ)
    (hcases : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X : Fin 3 → Fin 3 → ℝ,
      OrderedChart p k A d X (distinctOrders c) (distinctSigns c) → False)
    (X : Fin 3 → Fin 3 → ℝ) (orders : Fin 3 → Fin 3 → Fin 3)
    (hX : OrderedChart p k A d X orders ![![true, true, true], ![true, false, true], ![false, false, false]])
    (hm0 : orders 0 0=0) (hm1 : orders 1 0=1) (hm2 : orders 2 0=2) : False := by sorry
