-- Prove2me | Theorems.hex_03.hex_83.Thm_DirectedGlobalMincut_Sampling_repetition_amplification
-- name    : DirectedGlobalMincut.Sampling.repetition_amplification
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T06:20:10.975869+00:00
-- url     : https://prove2.me/theorems/03832bff-b09f-44df-8a97-51a69b9faed5
-- title:
--   Independent repetition: failure probability at most $2^{-R}$
-- statement:
--   Independent repetition amplifies a success probability above one half.
--
--   Let $\mu$ be a probability distribution on a finite set $\Omega$, and let $\mathrm{Good}\subseteq\Omega$ be an event with $\mu(\mathrm{Good})>1/2$. Draw $X_1,\dots,X_R$ independently from $\mu$. Then the probability that no draw is good is at most $2^{-R}$:
--
--   $$\Pr\big[\,X_i\notin\mathrm{Good}\ \text{for all } i\le R\,\big]=\sum_{x\in\Omega^R}\Big(\prod_{i=1}^R\mu(x_i)\Big)\,\mathbf 1\big[\forall i,\ x_i\notin \mathrm{Good}\big]\ \le\ 2^{-R}.$$
--
--   In the proof of Theorem 1.1, one sampled arborescence 1-respects a fixed rooted minimum cut $S^*$ with probability greater than $1/2$. So among $R=\lceil a\log_2 n\rceil$ independent samples, some tree 1-respects $S^*$ with probability at least $1-n^{-a}$, and cut recovery on that tree returns a rooted minimum cut.
--
--   **Formalization Note** The $R$-fold product law is written out explicitly as the sum over tuples $x:\mathrm{Fin}\,R\to\Omega$ of $\prod_i\mu(x_i)$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Theorem 1.1, p. 3: 'Repeat the above independently O(log n) times. ... With high probability, one tree 1-respects S*'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
open Classical
namespace DirectedGlobalMincut.Sampling

theorem repetition_amplification {α : Type} [Fintype α] (μ : PMF α) (good : α → Prop)
    (hμ : 1 / 2 < ∑ a, (μ a).toReal * (if good a then 1 else 0)) (R : ℕ) :
    ∑ x : Fin R → α, (∏ i, (μ (x i)).toReal) * (if ∀ i, ¬ good (x i) then 1 else 0) ≤
      (1 / 2) ^ R := by sorry

end DirectedGlobalMincut.Sampling
