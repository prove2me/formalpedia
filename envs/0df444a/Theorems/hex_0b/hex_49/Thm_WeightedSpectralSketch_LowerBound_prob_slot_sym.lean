-- Prove2me | Theorems.hex_0b.hex_49.Thm_WeightedSpectralSketch_LowerBound_prob_slot_sym
-- name    : WeightedSpectralSketch.LowerBound.prob_slot_sym
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:07:39.801235+00:00
-- url     : https://prove2.me/theorems/0b4927b3-8446-58a3-8226-8d2c0e49eaa4
-- title:
--   Slot symmetrization for uniform labelings
-- statement:
--   Let $X$ be a finite set of slots, $Y$ a finite set of vertices and $\sigma:X\to Y$ a uniformly random bijection (slot $x$ holds vertex $\sigma(x)$). Fix a set of slots $S$ and a slot $s\in S$. Let $Q_\sigma$ be a predicate on vertices that depends on $\sigma$, and assume it is unchanged when $\sigma$ is precomposed with any permutation of $X$ that fixes every slot outside $S$. Then
--   $$\Pr_\sigma\big[Q_\sigma(\sigma(s))\big]=\mathbb E_\sigma\left[\frac{\#\{u\in\sigma(S):Q_\sigma(u)\}}{|S|}\right].$$
--
--   In words: conditioning on everything outside $S$ and on the vertex set $\sigma(S)$, the vertex in slot $s$ is uniform in $\sigma(S)$. The source uses this to make the query endpoint $x$ a uniform vertex of a small set before applying Lemma 3.1.
--
--   **Formalization Note** Probabilities and expectations are the published uniform `prob` and `avg` over bijections `X ≃ Y`; the invariance hypothesis quantifies over permutations `τ` with `τ x = x` for `x ∉ S` and compares `Q (τ.trans σ)` with `Q σ`.
-- source:
--   Y. Chen, Y. Chen, M. Yang, A Tight Superlinear Lower Bound on the Sketching Dimension of Weighted Spectral Sparsification, STOC 2027 submission #109, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/109.pdf, pp. 14–16 and 23, the conditioning steps in the proofs of Lemmas 5.3, 5.4 and 6.2

import Mathlib
import Definitions.hex_b8.hex_7a.Def_WeightedSpectralSketch_LowerBound_Stat

namespace WeightedSpectralSketch.LowerBound

open Classical in
/-- Slot symmetrization (the conditioning step in the proofs of Lemmas 5.3, 5.4 and 6.2,
pp. 14–16, 23): let `σ : X ≃ Y` be a uniform labeling of slots by vertices, `S` a set of slots and
`s ∈ S`. If the predicate `Q σ` is unchanged when `σ` is precomposed with any permutation of the
slots supported in `S`, then the probability that the vertex `σ s` satisfies `Q σ` is the average
over `σ` of the fraction of vertices of `σ(S)` that satisfy `Q σ`. -/
theorem prob_slot_sym {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (S : Finset X) (s : X) (hs : s ∈ S) (Q : (X ≃ Y) → Y → Prop)
    (hQ : ∀ τ : Equiv.Perm X, (∀ x, x ∉ S → τ x = x) → ∀ σ : X ≃ Y, Q (τ.trans σ) = Q σ) :
    prob (fun σ : X ≃ Y => Q σ (σ s)) =
      avg (fun σ : X ≃ Y =>
        (((S.map σ.toEmbedding).filter (Q σ)).card : ℝ) / S.card) := by sorry

end WeightedSpectralSketch.LowerBound
