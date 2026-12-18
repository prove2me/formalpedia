-- Prove2me | Theorems.hex_3b.hex_7e.Thm_KIIDEdgeMatch_observation_2_4
-- name    : KIIDEdgeMatch.observation_2_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:41.56538+00:00
-- url     : https://prove2.me/theorems/3b7e21dc-3600-51c3-955e-383f2c0c6eac
-- title:
--   Observation 2.4 — if LP* < (1 − ϵ)n, Suggested Matching is (1 − 1/e)/(1 − ϵ) > 1 − 1/e + ϵ/2 competitive
-- statement:
--   **Observation 2.4.** For any $\epsilon>0$, if the type-graph satisfies $\mathrm{LP}^* < (1-\epsilon)\,n$, then Suggested Matching achieves a competitive ratio of $\frac{1-1/e}{1-\epsilon} > 1-1/e+\epsilon/2$. Three parts:
--
--   (a) for every $\epsilon>0$ and $\delta>0$ there is $N$ such that every type-graph with $\nu(G)\ge N$ and $\mathrm{LP}^*<(1-\epsilon)\nu(G)$ and every maximum matching $M^*$ have $\mathbb E[\mathrm{ALG}] \ge \big(\frac{1-1/e}{1-\epsilon}-\delta\big)\mathbb E[\mathrm{OPT}]$;
--
--   (b) $\frac{1-1/e}{1-\epsilon} > 1-1/e+\epsilon/2$ for every $\epsilon\in(0,1)$;
--
--   (c) for every $\epsilon>0$ there is $N$ such that every such type-graph with $\nu(G)\ge N$ and every $M^*$ have $\mathbb E[\mathrm{ALG}] > (1-1/e+\epsilon/2)\,\mathbb E[\mathrm{OPT}]$.
--
--   Differences from the source:
--   - reading: competitive ratio (1 − 1/e)/(1 − ϵ) (o(1) omitted, footnote 5) → (a) ∀ δ > 0, ∃ N: ν(G) ≥ N gives E[ALG] ≥ ((1 − 1/e)/(1 − ϵ) − δ)·E[OPT]; reason: the bound rests on Lemma 2.1, which holds only up to a factor 1 + o(1); the literal bound with no o(1) is unverified
--   - reading: (1 − 1/e)/(1 − ϵ) > 1 − 1/e + ϵ/2 for any ϵ > 0 → (b) for ϵ ∈ (0, 1), and (c) E[ALG] > (1 − 1/e + ϵ/2)·E[OPT] for ν(G) ≥ N; reason: for ϵ ≥ 1 the hypothesis LP* < (1 − ϵ)n is unsatisfiable (LP* ≥ 0) and (1 − 1/e)/(1 − ϵ) is not a ratio
--   - encoding: E[ALG], E[OPT] over KIID arrivals and the algorithm's internal randomness → finite uniform averages over E^m (`expect`) and the backward value recursion `algValue` over (arrival, decision) histories; reason: uniform i.i.d. arrivals give exactly these averages; a history-dependent selection probability is a behavioural strategy, which by Kuhn's theorem represents every randomized online algorithm
--   - encoding: every type-graph G(V, E) → finite types `V E : Type u` with a `TypeGraph V E`; reason: every finite instance is isomorphic to one in any universe
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Observation 2.4, p. 10 (PDF 11)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

universe u

namespace KIIDEdgeMatch

open Classical

/-- **Observation 2.4** (arXiv:2606.16537v1, p. 10, PDF 11): for any `ϵ > 0`, if the type-graph
satisfies `LP* < (1 − ϵ) · n`, then Suggested Matching achieves a competitive ratio of
`(1 − 1/e)/(1 − ϵ) > 1 − 1/e + ϵ/2`. Three parts:
(a) the ratio `(1 − 1/e)/(1 − ϵ)` up to the paper's `o(1)` (footnote 5): for every `δ > 0` there is
`N` such that every instance with `ν(G) ≥ N` and `LP* < (1 − ϵ)·ν(G)` and every maximum matching `M*`
have `E[ALG] ≥ ((1 − 1/e)/(1 − ϵ) − δ) · E[OPT]`;
(b) `(1 − 1/e)/(1 − ϵ) > 1 − 1/e + ϵ/2` for `ϵ ∈ (0, 1)`;
(c) for large `ν(G)` such instances have `E[ALG] > (1 − 1/e + ϵ/2) · E[OPT]`. -/
theorem observation_2_4 :
    (∀ ϵ : ℝ, 0 < ϵ → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
      ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
        G.LPstar < (1 - ϵ) * G.nu → ∀ M : Finset E, G.IsMaxMatching M →
          ((1 - 1 / Real.exp 1) / (1 - ϵ) - δ) * G.expOpt ≤ G.expAlg (suggestedAlg M)) ∧
    (∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 → 1 - 1 / Real.exp 1 + ϵ / 2 < (1 - 1 / Real.exp 1) / (1 - ϵ)) ∧
    (∀ ϵ : ℝ, 0 < ϵ → ∃ N : ℕ,
      ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
        G.LPstar < (1 - ϵ) * G.nu → ∀ M : Finset E, G.IsMaxMatching M →
          (1 - 1 / Real.exp 1 + ϵ / 2) * G.expOpt < G.expAlg (suggestedAlg M)) := by sorry

end KIIDEdgeMatch
