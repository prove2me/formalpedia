-- Prove2me | Theorems.hex_03.hex_84.Thm_KIIDEdgeMatch_bsm_value_decomp
-- name    : KIIDEdgeMatch.bsm_value_decomp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:55.479841+00:00
-- url     : https://prove2.me/theorems/0384621a-6e89-547a-be6b-b289d11de474
-- title:
--   $\mathbb E[\mathrm{ALG}] = (1-(1-1/m)^{\lfloor\rho m\rfloor})\,n + \mathbb E[m_2]$ for Boosted Suggested Matching
-- statement:
--   Let $G$ be a type-graph with $m$ edge types, let $M^*$ be a maximum matching of $G$, and let $\rho\in[0,1]$. Run Boosted Suggested Matching with the fixed parameter $\rho$: in the first $r=\lfloor\rho m\rfloor$ rounds it selects an arriving edge only if the edge belongs to $M^*$ and both endpoints are free, and afterwards it runs Greedy. Let $M_1$ and $M_2$ be the sets of edges selected in the two phases, and $m_2=|M_2|$. Then
--
--   $$\mathbb E[\mathrm{ALG}] \;=\; |M^*|\Bigl(1-\bigl(1-\tfrac1m\bigr)^{r}\Bigr) \;+\; \mathbb E[m_2].$$
--
--   Here $\mathbb E[\mathrm{ALG}]$ is the value of the online algorithm given by the backward recursion over histories, and $\mathbb E[m_2]$ is the expectation over the $m$ uniform arrivals of the size of the phase-2 Greedy matching run with the vertices of $M_1$ already matched.
--
--   This is the paper's decomposition $\mathbb E[\mathrm{ALG}]=\mathbb E[m_1]+\mathbb E[m_2]$ together with Equation (3), $\mathbb E[m_1]=\sum_{e\in M^*}\Pr[e\text{ arrives in phase }1]$, written with the exact finite-$m$ factor instead of its limit $e^{-\rho}$. Combined with Lemma 3.2, it reduces the competitive analysis of Boosted Suggested Matching to lower bounds on the unconstrained Greedy.
--
--   **Formalization Note** `bsmM2 M ρ ω` is the phase-2 Greedy matching on the arrivals after round $r$, with the vertices of $M_1$ labelled matched.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §3.1, Equation (3) and the decomposition E[ALG] = E[m1] + E[m2], p. 11 (PDF 12)

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch

open Classical

/-- Equation (3) and the decomposition `E[ALG] = E[m₁] + E[m₂]` of §3.1 (arXiv:2606.16537v1, p. 11,
PDF 12), with the exact finite-`m` phase-1 term: for Boosted Suggested Matching with a fixed
`ρ ∈ [0, 1]` fed with a maximum matching `M*`, and `r = ⌊ρ m⌋`,
`E[ALG] = |M*| · (1 − (1 − 1/m)^r) + E[m₂]`. -/
theorem bsm_value_decomp {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    G.expAlg (G.bsmFixedAlg M ρ) =
      (M.card : ℝ) * (1 - (1 - 1 / (G.m : ℝ)) ^ G.phaseOneRounds ρ) +
        G.expectList G.m (fun ω => ((G.bsmM2 M ρ ω).card : ℝ)) := by sorry

end KIIDEdgeMatch
