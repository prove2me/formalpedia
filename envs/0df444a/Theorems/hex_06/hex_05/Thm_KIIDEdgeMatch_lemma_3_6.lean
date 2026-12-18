-- Prove2me | Theorems.hex_06.hex_05.Thm_KIIDEdgeMatch_lemma_3_6
-- name    : KIIDEdgeMatch.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:45:23.154497+00:00
-- url     : https://prove2.me/theorems/0605ab3d-1267-5d7d-ab15-ee7bad02c072
-- title:
--   Lemma 3.6 — E[|F(k)|] ≥ (n − E[g(k)])·ln((n − E[g(k)])/(ϵn + E[g(k)]))
-- statement:
--   **Lemma 3.6.** Standing assumptions of §3.2 (p. 12–13): the type-graph admits a perfect matching, $\epsilon>0$ and $\mathrm{LP}^*\ge(1-\epsilon)\,n$. For any $k\ge0$, over $k$ KIID arrivals of the unconstrained Greedy,
--   $$\mathbb E[|F(k)|] \ge (n-\mathbb E[g(k)])\cdot\ln\frac{n-\mathbb E[g(k)]}{\epsilon n+\mathbb E[g(k)]}.$$
--
--   Differences from the source:
--   - encoding: (n − g)·ln((n − g)/(ϵn + g)) at g = n, i.e. 0·ln 0 → `Real.log 0 = 0`, so the right side is 0; reason: 0·ln 0 = 0 is the continuous extension; the argument is otherwise positive since ϵ > 0 and n ≥ 1
--   - encoding: E over the first k rounds → uniform average over E^k, any k ≥ 0 (k may exceed m); reason: the unconstrained Greedy of Section 3 runs on any number of i.i.d. arrivals
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 3.6, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 3.6** (arXiv:2606.16537v1, p. 13, PDF 14), Section 3.2 (the type-graph admits a perfect
matching, `LP* ≥ (1 − ϵ)·n`, `ϵ > 0`): for every `k ≥ 0`, over `k` KIID arrivals,
`E[|F(k)|] ≥ (n − E[g(k)]) · ln((n − E[g(k)])/(ϵ·n + E[g(k)]))`. -/
theorem lemma_3_6 {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)
    (hPM : G.HasPerfectMatching) (ϵ : ℝ) (hϵ : 0 < ϵ) (hLP : (1 - ϵ) * G.nu ≤ G.LPstar) (k : ℕ) :
    ((G.nu : ℝ) - G.expectList k (fun K => (G.gCount K : ℝ))) *
        Real.log (((G.nu : ℝ) - G.expectList k (fun K => (G.gCount K : ℝ))) /
          (ϵ * G.nu + G.expectList k (fun K => (G.gCount K : ℝ)))) ≤
      G.expectList k (fun K => ((G.freeEdges K).card : ℝ)) := by sorry

end KIIDEdgeMatch
