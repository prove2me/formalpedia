-- Prove2me | Theorems.hex_0b.hex_29.Thm_RandAKR_lemma_8
-- name    : RandAKR.lemma_8
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:20:34.019019+00:00
-- url     : https://prove2.me/theorems/0b2979c0-5b73-55c4-95bc-109946450397
-- title:
--   Lemma 8 — positive graphs have few isolates and large degree
-- statement:
--   Throughout, $f$ is a nontrivial increasing property of graphs on $n$ vertices, invariant under relabelling, $T=R_{1/3}(f)$ is its bounded-error randomized query complexity, $f^*(G)=1-f(\overline G)$ is its dual, and $d=\lceil\sqrt n\rceil$. The two *signs* are $f$ and $f^*$.
--
--   An *ordinary restriction* of order $N$ leaves free exactly the pairs inside a set $S$ of $N$ vertices, fixes every other pair, and is invariant under every permutation of $S$; so it is a graph property on $S$. On the dual sign the fixed pairs carry the complementary values. It is *nonconstant* if it takes both values.
--
--   Fix $\alpha>0$. There are $\delta>0$ and $n_0$ such that, whenever $n\ge n_0$ and $T\le\delta n^{3/2}$, every nonconstant ordinary restriction with free vertex set $S$, $|S|\ge\alpha n$, has the following two properties on each sign.
--
--   1. Every accepted graph $X$ on $S$ has few isolated vertices:
--   $$\#\{v\in S: v\text{ is isolated in }X\}<d .$$
--   2. Every graph on $S$ of maximum degree at most $d$ is rejected.
--
--   The second property yields the final contradiction in the proof of Theorem 1.
--
--   **Formalization Note** The paper's hypothesis $T=o(n^{3/2})$ and its $o(n)$ conclusions are stated with explicit constants: the threshold $\delta$ for $T\le\delta n^{3/2}$ and the threshold $n_0$ depend only on the linear-order fraction $\alpha$ and the tolerance $\varepsilon$ (where present), which is the uniformity declared at the start of Section 3. As in the paper, this is a step of a proof by contradiction: Theorem 1 implies that for small $\delta$ and large $n$ no such $f$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 6, Lemma 8, with the conventions of Section 3 (p. 5)

import Mathlib
import Definitions.hex_f8.hex_51.Def_RandAKR_Graph

namespace RandAKR
theorem lemma_8 (α : ℝ) (hα : 0 < α) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : SimpleGraph (Fin n) → Bool, IsLowCost δ f →
      ∀ (ρ : Restriction (SimpleGraph (Fin n))) (S : Finset (Fin n)), IsOrdinary f ρ S →
        α * n ≤ S.card → ρ.Nonconstant f →
        ∀ s : Bool,
          (∀ X, ρ.Accepts f s X → {v | v ∈ S ∧ ∀ u, ¬ X.Adj v u}.ncard < cutoff n) ∧
          ∀ X ≤ ρ.free, (∀ v, (X.neighborSet v).ncard ≤ cutoff n) → ¬ ρ.Accepts f s X := by sorry
end RandAKR
