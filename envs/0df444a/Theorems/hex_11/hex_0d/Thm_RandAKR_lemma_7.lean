-- Prove2me | Theorems.hex_11.hex_0d.Thm_RandAKR_lemma_7
-- name    : RandAKR.lemma_7
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:20:09.007363+00:00
-- url     : https://prove2.me/theorems/110d3972-ff5e-51a2-bfb4-b7bb402fed07
-- title:
--   Lemma 7 — small covers on the three templates
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   An *ordinary restriction* of order $N$ leaves free exactly the pairs inside a set $S$ of $N$ vertices, fixes every other pair, and is invariant under every permutation of $S$; so it is a graph property on $S$. On the dual sign the fixed pairs carry the complementary values. It is *nonconstant* if it takes both values.
--
--   On the free vertex set $S$ consider three *templates*: the clique, the disjoint union of two balanced cliques, and the balanced complete bipartite graph. A *restriction on a template* arises from an ordinary restriction by fixing every pair outside the template to the same value ($0$ or $1$).
--
--   Fix $\alpha>0$. There are $\delta>0$ and $n_0$ such that the following holds whenever $n\ge n_0$, $T\le\delta n^{3/2}$ and $|S|\ge\alpha n$. In every nonconstant restriction on a template, each of the two signs accepts some graph $X$ with
--   $$\text{a vertex cover of size less than } d=\lceil\sqrt n\rceil .$$
--
--   Small covers on both signs are the source of the packing arguments in Sections 3 and 4.
--
--   **Formalization Note** The paper's hypothesis $T=o(n^{3/2})$ and its $o(n)$ conclusions are stated with explicit constants: the threshold $\delta$ for $T\le\delta n^{3/2}$ and the threshold $n_0$ depend only on the linear-order fraction $\alpha$ and the tolerance $\varepsilon$ (where present), which is the uniformity declared at the start of Section 3. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 5, Lemma 7, with the conventions of Section 3 (p. 5)

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem lemma_7 (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card →
        ∀ (Λ : SimpleGraph (Fin n)) (fill : Bool), IsTemplate S Λ →
          (ρ.narrow Λ fill).Nonconstant f →
          ∀ s : Bool, ∃ X : SimpleGraph (Fin n), (ρ.narrow Λ fill).Accepts f s X ∧
            ∃ K : Finset (Fin n), X.IsVertexCover K ∧ K.card < cutoff n := by sorry
end RandAKR
