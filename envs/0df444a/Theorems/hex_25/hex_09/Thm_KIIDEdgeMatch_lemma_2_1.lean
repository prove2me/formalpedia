-- Prove2me | Theorems.hex_25.hex_09.Thm_KIIDEdgeMatch_lemma_2_1
-- name    : KIIDEdgeMatch.lemma_2_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:00.764166+00:00
-- url     : https://prove2.me/theorems/2509ca8e-9529-537b-9d75-add367b154b5
-- title:
--   Lemma 2.1 — the Natural LP bounds E[OPT] (corrected: E[OPT] ≤ (1 + δ)·LP* for large m)
-- statement:
--   **Lemma 2.1** (corrected). For online matching with KIID edge arrivals, $\mathrm{LP}^* \ge (1-o(1))\,\mathbb E[\mathrm{OPT}]$ as $m = |E|\to\infty$, uniformly over type-graphs: for every $\delta>0$ there is $M_0$ such that every type-graph with $|E|\ge M_0$ has $\mathbb E[\mathrm{OPT}] \le (1+\delta)\,\mathrm{LP}^*$.
--
--   The printed statement $\mathrm{LP}^*\ge\mathbb E[\mathrm{OPT}]$ fails at every finite $m$: for one vertex pair joined by $m$ parallel edge types, $\mathbb E[\mathrm{OPT}] = 1 > 1-e^{-m} = \mathrm{LP}^*$ (for $m = 1$: $1 > 1 - 1/e$). The proof (p. 23, PDF 24) shows $\sum_{e\in S} y_e \le 1-(1-|S|/m)^m$ and then writes "$= 1-e^{-|S|}$ since $m$ is sufficiently large", but $(1-s/m)^m < e^{-s}$; footnote 5 says such $o(1)$ terms are omitted.
--
--   Differences from the source:
--   - correction: LP* ≥ E[OPT] → ∀ δ > 0, ∃ M₀, ∀ G with |E| ≥ M₀: E[OPT] ≤ (1 + δ)·LP*; reason: false at every finite m: one vertex pair with m parallel types has E[OPT] = 1 > 1 − e^{−m} = LP* (m = 1: LP* = 1 − 1/e); the proof's step 1 − (1 − |S|/m)^m = 1 − e^{−|S|} holds only as m → ∞ (footnote 5), and max_{1≤s≤m} (1 − (1 − s/m)^m)/(1 − e^{−s}) → 1
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Lemma 2.1, p. 8 (PDF 9); proof p. 23 (PDF 24); footnote 5 p. 10 (PDF 11)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_55.hex_94.Def_KIIDEdgeMatch_Core_NaturalLP

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Lemma 2.1** (arXiv:2606.16537v1, p. 8, PDF 9), corrected to the asymptotic form of its proof
(p. 23, PDF 24) and footnote 5: `LP* ≥ (1 − o(1)) · E[OPT]` as `m = |E| → ∞`, uniformly over
type-graphs; i.e. for every `δ > 0` there is `M₀` with `E[OPT] ≤ (1 + δ) · LP*` whenever
`|E| ≥ M₀`. The printed `LP* ≥ E[OPT]` fails for every finite `m` (e.g. a single edge type:
`LP* = 1 − 1/e < 1 = E[OPT]`). -/
theorem lemma_2_1 :
    ∀ δ : ℝ, 0 < δ → ∃ M₀ : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E),
      M₀ ≤ G.m → G.expOpt ≤ (1 + δ) * G.LPstar := by sorry

end KIIDEdgeMatch
