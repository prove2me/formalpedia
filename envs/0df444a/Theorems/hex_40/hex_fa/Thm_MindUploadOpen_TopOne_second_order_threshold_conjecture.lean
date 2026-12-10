-- Prove2me | Theorems.hex_40.hex_fa.Thm_MindUploadOpen_TopOne_second_order_threshold_conjecture
-- name    : MindUploadOpen.TopOne.second_order_threshold_conjecture
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-10T17:31:55.504515+00:00
-- url     : https://prove2.me/theorems/40fabd01-8cbf-5338-a6b4-702d018eddcd
-- title:
--   Conjecture 1 — 想起容量の二次補正
-- statement:
--   完全想起可能性の確率が1/2に達する最小の正の次元をd_c(n)とします。n→∞において、[d_c(n)²/n−2 log n]/log log nが−3へ収束するという予想です。原著のd_c(n)²=n(2 log n−3 log log n+o(log log n))を同値な極限で表しています。有限個の小さいnでの実数除算・対数の全域化は極限に影響しません。
-- source:
--   Barnfield, Kim, Nichani, Lee and Lu, Sharp Capacity Thresholds in Linear Associative Memory: From Top-1 Retrieval to Tail-Average Learning, arXiv:2605.05189v2 (19 Aug 2026), Sections 1-2, equations (1)-(3), (12)-(13), (22), Conjecture 1. https://arxiv.org/html/2605.05189v2 Conjecture 1, equation (22). 原著最新版で未解決と明記。

import Definitions.hex_4d.hex_6b.Def_MOP_TopOne

namespace MindUploadOpen.TopOne
open Filter
theorem second_order_threshold_conjecture :
    Tendsto (fun n : ℕ =>
      (((criticalDimension n : ℝ) ^ 2 / (n : ℝ)) - 2 * Real.log n) /
        Real.log (Real.log n)) atTop (nhds (-3 : ℝ)) := by sorry
end MindUploadOpen.TopOne
