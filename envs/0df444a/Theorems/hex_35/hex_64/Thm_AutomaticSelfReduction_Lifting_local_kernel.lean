-- Prove2me | Theorems.hex_35.hex_64.Thm_AutomaticSelfReduction_Lifting_local_kernel
-- name    : AutomaticSelfReduction.Lifting.local_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:01.563037+00:00
-- url     : https://prove2.me/theorems/3564963e-d592-479b-aa9c-763d24de7db4
-- title:
--   Conditional output law at a black node is a graph-independent product law
-- statement:
--   Let $A$ be a $(t+1)$-round white algorithm with label set $\Sigma$ and shared randomness $(S,\mu)$, and assume $\delta=0$ or $\Delta>0$. There are numbers $p_{j,\ell}(s,x)$, defined for a shared sample $s$, a radius-$t$ view $x$ of a black node, a port $j$ and a label $\ell$, such that
--
--   1. for all $s,x$ and $j$, $(p_{j,\ell}(s,x))_{\ell\in\Sigma}$ is a probability vector, and each $p_{j,\ell}$ is measurable in $(s,x)$;
--   2. for every $(\Delta,\delta)$-biregular graph $G$ of girth at least $2t+5$, every black node $v$ and every function $F(s,x,Z)\in[0,\infty]$ measurable in $(s,x)$,
--
--   $$
--   \mathbb E\bigl[F(s,x_v,X_v)\bigr]=\mathbb E\Bigl[\sum_{Z\in\Sigma^{\delta}}\prod_{j=1}^{\delta}p_{j,Z_j}(s,x_v)\,F(s,x_v,Z)\Bigr],
--   $$
--
--   where $x_v$ is the view of $v$ after $t$ rounds and $X_v=(X_1,\dots,X_\delta)$ the labels that $A$ outputs on the edges at the ports $1,\dots,\delta$ of $v$.
--
--   In words: conditionally on the radius-$t$ view of $v$, the outputs on the edges of $v$ are independent with laws $p_j(s,x_v)$ that depend only on $(s,x_v)$ and not on the graph. This is the probabilistic core of the one-round speedup.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, proof of Lemma 5.3 (printed p. 14): $\Pr[C]=\prod_i p_{i,\ell_i}$ by independence, and §5.1 (printed p. 13): $p_\ell=\Pr[u$ outputs $\ell$ towards $v\mid B_{T-1}(v)]$

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local
import Definitions.hex_26.hex_3a.Def_AutomaticSelfReduction_Lifting_Discrepancy

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem local_kernel {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] {Δ δ t : ℕ} (hdeg : δ = 0 ∨ 0 < Δ) [Nonempty L]
    (A : Algorithm S L Δ δ (t + 1)) :
    ∃ p : S → State δ Δ t → Fin δ → L → ℝ,
      (∀ s x, IsProbVectors (p s x)) ∧
      (∀ j ℓ, Measurable (fun z : S × State δ Δ t => p z.1 z.2 j ℓ)) ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), G.GirthAtLeast (2 * t + 5) → ∀ b : Fin G.nB,
      ∀ F : S → State δ Δ t → (Fin δ → L) → ENNReal,
        (∀ Z, Measurable (fun z : S × State δ Δ t => F z.1 z.2 Z)) →
        ∫⁻ ω, F ω.1 ((states G ω t).2 b)
            (fun j => output A G ω (G.edge.symm (b, (ω.2.2 b).1.perm j))) ∂(randMeasure μ G) =
        ∫⁻ ω, ∑ Z : Fin δ → L, ENNReal.ofReal (tupleProb (p ω.1 ((states G ω t).2 b)) Z) *
            F ω.1 ((states G ω t).2 b) Z ∂(randMeasure μ G) := by sorry

end AutomaticSelfReduction.Lifting
