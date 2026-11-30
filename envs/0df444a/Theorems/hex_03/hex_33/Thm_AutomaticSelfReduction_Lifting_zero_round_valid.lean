-- Prove2me | Theorems.hex_03.hex_33.Thm_AutomaticSelfReduction_Lifting_zero_round_valid
-- name    : AutomaticSelfReduction.Lifting.zero_round_valid
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:50:11.928699+00:00
-- url     : https://prove2.me/theorems/03333e8a-f259-40b0-a9e7-b1939a921502
-- title:
--   Zero expected white error can be made zero white error for $0$-round algorithms
-- statement:
--   Let $\Pi=(\Sigma,\Delta,\delta,C_W,C_B)$ be a problem with $C_W\neq\emptyset$ and let $A$ be a $0$-round white algorithm with shared randomness $(S,\mu)$. There is a $0$-round algorithm $A_0$ that outputs a configuration of $C_W$ at every white node on every execution and that has the same expected error as $A$ on every graph $G$ on which the expected white error of $A$ is $0$:
--
--   $$
--   \mathbb E[\operatorname{err}(A,G)]\text{ with }\mathbb E[\operatorname{err}_W(A,G)]=0\ \Longrightarrow\ \mathbb E[\operatorname{err}(A_0,G)]=\mathbb E[\operatorname{err}(A,G)].
--   $$
--
--   The algorithm $A_0$ replaces the output of $A$ by a fixed configuration of $C_W$ whenever it is invalid; this happens with probability $0$ when the expected white error is $0$. This connects the expected-error hypothesis on the given algorithm with the lower bound hypothesis of Theorem 5.1, which ranges over $0$-round algorithms that are valid on every execution.
-- source:
--   Balliu, d'Amore, Olivetti, Distributed Lower Bounds via Automatic Self-Reduction, STOC 2027 submission #338, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/338.pdf, remark after Lemma 5.2 (printed p. 13): assuming zero white error is without loss of generality

import Definitions.hex_b3.hex_49.Def_AutomaticSelfReduction_Lifting_Local

open MeasureTheory

namespace AutomaticSelfReduction.Lifting

theorem zero_round_valid {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    {L : Type} [Fintype L] [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ) (hW : P.CW.Nonempty)
    (A : Algorithm S L Δ δ 0) :
    ∃ A₀ : Algorithm S L Δ δ 0, A₀.WhiteValid P ∧
      ∀ {n : ℕ} (G : Instance n Δ δ), expWhiteError P μ A G = 0 →
        expError P μ A₀ G = expError P μ A G := by sorry

end AutomaticSelfReduction.Lifting
