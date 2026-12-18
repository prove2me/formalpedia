-- Prove2me | Theorems.hex_2d.hex_7f.Thm_KIIDEdgeMatch_theorem_4_1
-- name    : KIIDEdgeMatch.theorem_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:33.764479+00:00
-- url     : https://prove2.me/theorems/2d7f9076-276d-5940-9f7a-f445093a8e26
-- title:
--   Theorem 4.1 — no online algorithm is better than 0.845-competitive (hard instance K₄)
-- statement:
--   **Theorem 4.1.** No online algorithm can be better than $0.845$-competitive for online matching with KIID edge arrivals.
--
--   Formally, as in the proof: on the type-graph $K_4$ (4 vertices, 6 edge types, $m = 6$), every online algorithm $A$, randomized and history-dependent, has $\mathbb E[\mathrm{ALG}_A] < 0.845\cdot\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - reading: 'No online algorithm can be better than 0.845-competitive' (the competitive ratio is an infimum over type-graphs) → on the single instance K₄ every online algorithm has E[ALG] < 0.845·E[OPT]; reason: the proof exhibits this instance; a ratio below 0.845 on one type-graph bounds the infimum
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Theorem 4.1, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
import Definitions.hex_8c.hex_46.Def_KIIDEdgeMatch_Hard_K4

namespace KIIDEdgeMatch

open Classical

/-- **Theorem 4.1** (arXiv:2606.16537v1, p. 19, PDF 20): no online algorithm can be better than
0.845-competitive for online matching with KIID edge arrivals. As in the proof, on the type-graph
`K₄` (4 vertices, 6 edge types, `m = 6`) every online algorithm, randomized and history-dependent,
has `E[ALG] < 0.845 · E[OPT]`. -/
theorem theorem_4_1 : ∀ A : OnlineAlg K4Edge, K4.expAlg A < 0.845 * K4.expOpt := by sorry

end KIIDEdgeMatch
