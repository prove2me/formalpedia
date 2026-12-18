-- Prove2me | Theorems.hex_18.hex_fb.Thm_KIIDEdgeMatch_lemma_3_7
-- name    : KIIDEdgeMatch.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:33.030972+00:00
-- url     : https://prove2.me/theorems/18fb68a9-e48a-563f-a1b7-15ee31888dd4
-- title:
--   Lemma 3.7 — per realization, |F(k)| ≥ (n − g(k))·ln((n − g(k))/(ϵn + g(k)))
-- statement:
--   **Lemma 3.7.** Standing assumptions of §3.2 (p. 12–13): the type-graph admits a perfect matching, $\epsilon>0$ and $\mathrm{LP}^*\ge(1-\epsilon)\,n$. For any $k\ge0$ and every realization of the first $k$ arrivals, the unconstrained Greedy leaves
--   $$|F(k)| \ge (n-g(k))\cdot\ln\frac{n-g(k)}{\epsilon n+g(k)}.$$
--
--   Differences from the source:
--   - encoding: (n − g)·ln((n − g)/(ϵn + g)) at g = n, i.e. 0·ln 0 → `Real.log 0 = 0`, so the right side is 0; reason: 0·ln 0 = 0 is the continuous extension; the argument is otherwise positive since ϵ > 0 and n ≥ 1
--   - encoding: for any k ≥ 0 (per realization) → for every finite arrival list K (k = |K|, any length); reason: Section 3's unconstrained Greedy runs on any sequence; the statement is per realization
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.7, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.7** (arXiv:2606.16537v1, p. 13, PDF 14), Section 3.2 (the type-graph admits a perfect
matching, `LP* ≥ (1 − ϵ)·n`, `ϵ > 0`): for every `k ≥ 0` and every realization of the first `k`
arrivals, unconstrained Greedy leaves `|F(k)| ≥ (n − g(k)) · ln((n − g(k))/(ϵ·n + g(k)))`. -/
theorem lemma_3_7 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar)
    (K : List E) :
    ((G.nu : ℝ) - G.gCount K) * Real.log (((G.nu : ℝ) - G.gCount K) / (ϵ * G.nu + G.gCount K)) ≤
      ((G.freeEdges K).card : ℝ) := by sorry

end KIIDEdgeMatch
