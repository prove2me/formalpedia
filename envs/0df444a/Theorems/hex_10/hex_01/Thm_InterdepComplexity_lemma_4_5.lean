-- Prove2me | Theorems.hex_10.hex_01.Thm_InterdepComplexity_lemma_4_5
-- name    : InterdepComplexity.lemma_4_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:08:29.460485+00:00
-- url     : https://prove2.me/theorems/1001dc4a-4bfc-5f67-bc5f-a5d1daa8e76c
-- title:
--   Lemma 4.5: integrality of $T(\sigma)$ follows from integrality for all total extensions
-- statement:
--   Let $\sigma$ be a collection of strict partial orders $\sigma_i(s_{-i})$ on $[k]$. If $T(\tilde\sigma)$ has integral vertices for every collection $\tilde\sigma$ of strict total orders with $\sigma_i(s_{-i})\subseteq\tilde\sigma_i(s_{-i})$ for all $i,s_{-i}$, then $T(\sigma)$ has integral vertices.
--
--   Differences from the source:
--   - reading: "if $T(\tilde\sigma)$ has integral vertices for collection of strict total order $\tilde\sigma$ such that $\sigma\subset\tilde\sigma$" → for every such $\tilde\sigma$; $\subset$ read as inclusion $\subseteq$; reason: the proof shows $V(\sigma)\subseteq\bigcup_{\tilde\sigma}V(\tilde\sigma)$ and Proposition 4.6 uses the lemma to assume $\sigma$ total, which needs every extension
--   - generalization: $\sigma$ induced by values or costs → any collection of strict partial orders; reason: induced orderings are strict partial orders (p. 5); the proof uses only that
--   - encoding: agents $[n]$ and signals $[k]=\{1,\dots,k\}$ (1-based) → `Fin n` agents and `Fin k` signals, 0-based (paper's agent $i$ is `i-1`, signal $s_i$ is `s_i-1`); reason: Lean convention; same instances
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 4.5, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-- **Lemma 4.5** (Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence,
arXiv:2603.18668v1, Lemma 4.5, p. 16 (PDF 17)). The truthful polytope `T(σ)` has integral
vertices if `T(σ̃)` has integral vertices for every collection of strict total orders `σ̃` with
`σ ⊆ σ̃`.

**Formalization Note.** `σ` is any collection of strict (partial) orders `σ_i(s_{-i})` on `[k]`
(every order induced by values or costs is one, p. 5); `σ̃` ranges over the collections of strict
total orders (`IsStrictTotalOrder`) containing `σ` pairwise. Integral vertices: every extreme
point of the polytope has integer coordinates (`HasIntegralVertices`). -/
theorem lemma_4_5 {n k : ℕ} (σ : SignalOrders n k)
    (hσ : ∀ i r, IsStrictOrder (Fin k) (σ i r)) :
    (∀ τ : SignalOrders n k, (∀ i r, IsStrictTotalOrder (Fin k) (τ i r)) →
      (∀ i r t t', σ i r t t' → τ i r t t') → HasIntegralVertices (truthfulPolytope τ)) →
    HasIntegralVertices (truthfulPolytope σ) := by sorry

end InterdepComplexity
