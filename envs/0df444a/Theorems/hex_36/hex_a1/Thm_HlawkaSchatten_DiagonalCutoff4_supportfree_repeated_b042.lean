-- Prove2me | Theorems.hex_36.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_supportfree_repeated_b042
-- name    : HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b042
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-28T21:27:33.107364+00:00
-- url     : https://prove2.me/theorems/36a15885-1e91-4c30-b6bd-feb46f8bcc42
-- title:
--   Reusable support-free repeated-chart block 126 to 128
-- statement:
--   For 17/4 ≤ p ≤ 6, the displayed ordered-chart parameters exclude each repeated canonical chart in [126,129).
-- source:
--   Sharp diagonal Hlawka campaign: https://prove2.me/campaigns/sharp-diagonal-hlawka-constant . Analytic strengthening of the proved cutoff-six method. Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa, bwdaugherty and Yuxuan Xu.

import Definitions.hex_57.hex_e9.Def_HlawkaSchatten_DiagonalCutoff4_FiniteCharts
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem HlawkaSchatten.DiagonalCutoff4.supportfree_repeated_b042 (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ 6)
    (c : Fin 323) (hlo : 126 ≤ c.val) (hhi : c.val < 129)
    (X : Fin 3 → Fin 3 → ℝ)
    (hX : OrderedChart p (156711/100000 : ℝ) (11517/6250 : ℝ) (3861/5000 : ℝ) X (repeatedOrders c) (repeatedSigns c)) : False := by sorry
