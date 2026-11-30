-- Prove2me | Theorems.hex_34.hex_03.Thm_AutomaticSelfReduction_Lifting_lemma_5_2_swap
-- name    : AutomaticSelfReduction.Lifting.lemma_5_2_swap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:09.303787+00:00
-- url     : https://prove2.me/theorems/3403ff51-2a1a-5e0b-a832-9bb2f181e74a
-- title:
--   One-round speedup with error factor $16(1+b)$, swapped-colour form
-- statement:
--   Let $\Pi=(\Sigma,\Delta,\delta,C_W,C_B)$ be a normalized, 2-separated, $b$-dominant problem, let $(S,\mu)$ be a shared-randomness probability space and let $\mathcal G$ be a family of $(\Delta,\delta)$-biregular 2-coloured graphs on $n$ vertices, all of girth at least $2t+5$. Let $A$ be a $(t+1)$-round white algorithm for $\Pi$ whose expected white error is $0$ on every graph of $\mathcal G$. Then there is a $t$-round algorithm $A'$ run by the black nodes, i.e. a white algorithm for the colour-swapped problem $\Pi^{\mathrm{sw}}=(\Sigma,\delta,\Delta,C_B,C_W)$ on the swapped graphs, which outputs a configuration of $C_B$ at every black node on every execution, and satisfies for every $G\in\mathcal G$
--
--   $$
--   \mathbb E\bigl[\operatorname{err}_{\Pi^{\mathrm{sw}}}(A',G^{\mathrm{sw}})\bigr]\ \le\ 16(1+b)\,\mathbb E\bigl[\operatorname{err}_{\Pi}(A,G)\bigr].
--   $$
--
--   By Observation 4.1, $\Pi^{\mathrm{sw}}$ is $R(\Pi)$ up to renaming of labels, so this is Lemma 5.2 of the paper with the error bound stated multiplicatively; it is the step iterated in the proof of Theorem 5.1.
--
--   **Formalization Note** The time is written $t+1$ and the girth bound $2(t+1)+3=2t+5$ to avoid natural-number subtraction; errors are lower Lebesgue integrals in $[0,\infty]$.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, Lemma 5.2 (printed pp. 12-13) and its proof in §5.1 and §5.4 (printed pp. 13-14, 20-21), combined with Observation 4.1

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem lemma_5_2_swap {L : Type} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) (b : ℕ) (hb : P.Dominant b)
    {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (n t : ℕ) (𝒢 : Set (Instance n Δ δ))
    (hgirth : ∀ G ∈ 𝒢, G.GirthAtLeast (2 * t + 5))
    (A : Algorithm S L Δ δ (t + 1)) (hA : ∀ G ∈ 𝒢, expWhiteError P μ A G = 0) :
    ∃ A' : Algorithm S L δ Δ t, A'.WhiteValid P.swap ∧
      ∀ G ∈ 𝒢, expError P.swap μ A' G.swap ≤ 16 * (1 + (b : ENNReal)) * expError P μ A G := by sorry

end AutomaticSelfReduction.Lifting
