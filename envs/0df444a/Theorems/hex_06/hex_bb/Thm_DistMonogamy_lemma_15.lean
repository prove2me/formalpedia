-- Prove2me | Theorems.hex_06.hex_bb.Thm_DistMonogamy_lemma_15
-- name    : DistMonogamy.lemma_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:10.915418+00:00
-- url     : https://prove2.me/theorems/06bb9723-e55f-5869-ae7b-1e2411b4b795
-- title:
--   Lemma 15: $\vartheta_\mu(G)\le\frac{N}{D+s}(s+\mu D)$ for a $D$-regular graph with $s=-\lambda_{\min}(A)>0$
-- statement:
--   Let $G$ be a $D$-regular graph on $N$ vertices with adjacency matrix $A$ and $s=-\lambda_{\min}(A)>0$. Then for all $\mu\ge0$,
--   $$\vartheta_\mu(G)\le\frac{N}{D+s}\,(s+\mu D).$$
--
--   Differences from the source:
--   - encoding: G on N vertices, A the N×N 0/1 adjacency matrix, λ_min → vertex set any finite type V with N = card V, A = G.adjMatrix ℝ, λ_min = least Mathlib eigenvalue of the Hermitian matrix A; reason: N = |V|; a relabeling of the vertices; A is real symmetric, hence Hermitian
--   - encoding: ϑ_µ := max of Eq. (2) → theta = sSup of the set of values of Eq. (2); reason: the set is nonempty and bounded by |V|, so the supremum is the max whenever the max exists (Lemma 13 states the attainment)
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Lemma 15, p. 8

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false

namespace DistMonogamy

/-- Lemma 15, arXiv:2607.08591v2, p. 8, Eq. (S1.6). Let `G` be `D`-regular on `N` vertices with
`s = −λ_min(A) > 0`, `A` the adjacency matrix. Then for all `µ ≥ 0`,
`ϑ_µ(G) ≤ N/(D + s) · (s + µ D)`. -/
theorem lemma_15 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : ℕ) (hreg : G.IsRegularOfDegree D)
    (hs : 0 < -lambdaMin (G.adjMatrix ℝ)) (μ : ℝ) (hμ : 0 ≤ μ) :
    theta G μ ≤
      (Fintype.card V : ℝ) / (D + -lambdaMin (G.adjMatrix ℝ)) *
        (-lambdaMin (G.adjMatrix ℝ) + μ * D) := by sorry

end DistMonogamy
