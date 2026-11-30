-- Prove2me | Theorems.hex_01.hex_92.Thm_MildHamilton_Main_hypergeom_tails
-- name    : MildHamilton.Main.hypergeom_tails
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:10.052367+00:00
-- url     : https://prove2.me/theorems/0192be66-7fd8-4541-86df-ab119b795c89
-- title:
--   Chernoff tails for the hypergeometric distribution (counting form)
-- statement:
--   Let $\Omega$ be a finite set with $|\Omega|=n$, let $N\subseteq\Omega$, let $s\le n$, and let $U$ be a uniformly random $s$-subset of $\Omega$. Put $X=|U\cap N|$ and $\mu=\mathbb E X=|N|s/n$. Then:
--
--   1. for $0\le\varepsilon\le1$: $\ \mathbb P\bigl(X\ge(1+\varepsilon)\mu\bigr)\le e^{-\varepsilon^2\mu/3}$;
--   2. for $0\le\varepsilon<1$: $\ \mathbb P\bigl(X\le(1-\varepsilon)\mu\bigr)\le e^{-\varepsilon^2\mu/2}$;
--   3. for every $x\ge7\mu$: $\ \mathbb P(X\ge x)\le e^{-x}$.
--
--   These are the "standard hypergeometric concentration" estimates invoked throughout the proofs of Lemma 2.2, Lemma 4.7 and Theorem 1.3. They follow from the binomial moment-generating-function bounds, which dominate the hypergeometric ones.
--
--   **Formalization Note.** Probabilities are in multiplied counting form (`UniformProbLE`) over `Finset.powersetCard s univ`.
-- source:
--   Muyesser, Hamiltonicity of mildly pseudorandom regular graphs, STOC 2027 submission #233, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/233.pdf, standard hypergeometric concentration, used in the proofs of Lemma 2.2 (display (8), p. 5), Lemma 4.7 (p. 10) and Theorem 1.3 (pp. 12-13)

import Mathlib
import Definitions.hex_69.hex_7e.Def_MildHamilton_Main_Spectral
import Definitions.hex_8b.hex_99.Def_MildHamilton_Main_Assembly
import Definitions.hex_03.hex_19.Def_ExplicitExpanders_Attach_IsNDLambda

namespace MildHamilton.Main

open Classical in
/-- Chernoff-type tails for the hypergeometric distribution, in counting form: for a fixed set `N` and a
uniformly random `s`-subset `U` of a ground set of size `n`, with `μ = |N| s / n`. -/
theorem hypergeom_tails {α : Type*} [Fintype α] [DecidableEq α] (N : Finset α) (s : ℕ)
    (hs : s ≤ Fintype.card α) :
    (∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => (1 + ε) * ((N.card : ℝ) * s / Fintype.card α) ≤ ((U ∩ N).card : ℝ))
        (Real.exp (-(ε ^ 2 * ((N.card : ℝ) * s / Fintype.card α) / 3)))) ∧
    (∀ ε : ℝ, 0 ≤ ε → ε < 1 →
      UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => ((U ∩ N).card : ℝ) ≤ (1 - ε) * ((N.card : ℝ) * s / Fintype.card α))
        (Real.exp (-(ε ^ 2 * ((N.card : ℝ) * s / Fintype.card α) / 2)))) ∧
    (∀ x : ℝ, 7 * ((N.card : ℝ) * s / Fintype.card α) ≤ x →
      UniformProbLE (Finset.powersetCard s (Finset.univ : Finset α))
        (fun U => x ≤ ((U ∩ N).card : ℝ)) (Real.exp (-x))) := by sorry

end MildHamilton.Main
