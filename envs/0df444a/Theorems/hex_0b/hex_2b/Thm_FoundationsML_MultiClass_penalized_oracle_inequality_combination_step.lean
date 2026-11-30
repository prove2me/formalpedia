-- Prove2me | Theorems.hex_0b.hex_2b.Thm_FoundationsML_MultiClass_penalized_oracle_inequality_combination_step
-- name    : FoundationsML.MultiClass.penalized_oracle_inequality_combination_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:38:58.364903+00:00
-- url     : https://prove2.me/theorems/0b2b4a6b-6383-5e25-82d8-5c5e00b97121
-- title:
--   Oracle-inequality combination: penalized-infimum gap forces a uniform deviation (Koltchinskii–Panchenko, proof of Theorem 15)
-- statement:
--   This theorem isolates the combination step in Koltchinskii and Panchenko's proof of the oracle inequality in Theorem 15, for penalized margin-based selection of neural networks.
--
--   Let $I$ be a nonempty index set; in the paper $I$ is the set of pairs $(f,\delta)$ with $f\in\mathcal F$ and $\delta\in(0,1]$. Let $(\Omega,\mu)$ be a measure space of samples. For $i\in I$, let
--
--   - $P_i\ge0$ be a true probability (in the paper $P\{\tilde f\le2\delta\}$);
--   - $P_{n,i}(\omega)\ge0$ its empirical counterpart (in the paper $P_n\{\tilde f\le\delta\}$);
--   - $\Psi_i\ge0$ a penalty (in the paper $\Psi_n(f;\delta)$).
--
--   Let $R:\Omega\to\mathbb R$ be any random quantity (in the paper the risk $P\{\tilde f_S\le0\}$ of the selected classifier), and let $t,c\in\mathbb R$ (in the paper $c=2/\sqrt n$). Then:
--
--   1. **(deterministic step)** for every sample $\omega$, if
--   $$
--   \inf_{i\in I}\big[P_{n,i}(\omega)+\Psi_i\big]+t+c>\inf_{i\in I}\big[P_i+2\Psi_i\big]+2t+2c,
--   $$
--   then there is $i\in I$ with $P_{n,i}(\omega)>P_i+\Psi_i+t+c$;
--   2. **(union bound)**
--   $$
--   \mu\Big\{R>\inf_i[P_i+2\Psi_i]+2t+2c\Big\}\le\mu\Big\{R>\inf_i[P_{n,i}+\Psi_i]+t+c\Big\}+\mu\Big\{\exists i:\ P_{n,i}>P_i+\Psi_i+t+c\Big\}.
--   $$
--
--   In the paper, the first event on the right has probability at most $2(3-2\zeta(\alpha))^{-1}e^{-2t^2}$ by the first bound of Theorem 15, and so does the second, by the uniform bound derived from Theorems 13 and 14. Hence the distribution-dependent oracle bound holds with probability at least $1-4(3-2\zeta(\alpha))^{-1}e^{-2t^2}$.
--
--   **Formalization Note** The sets need not be measurable: the inequality holds for the outer measure $\mu$, by monotonicity and subadditivity. The infima are `iInf` over $I$; nonnegativity makes them bounded below.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 15, p. 33: 'If now inf_f inf_delta [P_n({f <= delta}) + Psi_n(f; delta)] + t + 2/sqrt(n) > inf_f inf_delta [P{f <= 2 delta} + 2 Psi_n(f; delta)] + 2t + 4/sqrt(n), then exists f, delta: P_n{f <= delta} > [P{f <= 2delta} + Psi_n(f;delta)] + t + 2/sqrt(n). Combining this with the first bound gives ...'

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory
theorem penalized_oracle_inequality_combination_step {Ω I : Type} [MeasurableSpace Ω] (μ : Measure Ω) [Nonempty I]
    (R : Ω → ℝ) (Pn : Ω → I → ℝ) (P Ψ : I → ℝ) (hPn : ∀ ω i, 0 ≤ Pn ω i) (hP : ∀ i, 0 ≤ P i)
    (hΨ : ∀ i, 0 ≤ Ψ i) (t c : ℝ) :
    (∀ ω, (⨅ i, (Pn ω i + Ψ i)) + t + c > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c →
      ∃ i, Pn ω i > P i + Ψ i + t + c) ∧
    μ {ω | R ω > (⨅ i, (P i + 2 * Ψ i)) + 2 * t + 2 * c} ≤
      μ {ω | R ω > (⨅ i, (Pn ω i + Ψ i)) + t + c} +
        μ {ω | ∃ i, Pn ω i > P i + Ψ i + t + c} := by sorry

end FoundationsML.MultiClass
