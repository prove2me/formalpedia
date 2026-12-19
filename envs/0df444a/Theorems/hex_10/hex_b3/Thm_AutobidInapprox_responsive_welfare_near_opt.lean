-- Prove2me | Theorems.hex_10.hex_b3.Thm_AutobidInapprox_responsive_welfare_near_opt
-- name    : AutobidInapprox.responsive_welfare_near_opt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:27:35.084758+00:00
-- url     : https://prove2.me/theorems/10b390b9-5a02-5bbd-acbc-2d22259ed2d1
-- title:
--   Responsive learning sequences with near-optimal welfare (per-sequence $c$)
-- statement:
--   Let $I$ be a plain autobidding instance with a nonempty set $N$ of autobidders, items $S$, nonnegative values $v_{ij}\ge 0$ and multiplier cap $M\ge 1$. Let $0<\mu<1$, $\alpha>0$ and $\beta>0$. Then there is $T_0$ such that for every number of rounds $T\ge T_0$ there exists an $(\alpha,\beta,\mu)$-approximate responsive learning sequence $(m^{(t)},x^{(t)})_{t\le T}$ (Definition 4.7, with Item 3 as formalized: the constant $c>0$ may depend on the sequence) whose average welfare satisfies
--
--   $$
--   \Bigl(1-\frac{|N|}{T}\Bigr)\,\mathrm{OPT}(I)\;\le\;\frac1T\sum_{t=1}^{T}\sum_{i\in N}\sum_{j\in S}x^{(t)}_{ij}v_{ij},
--   $$
--
--   where $\mathrm{OPT}(I)=\sup_{x^*}\sum_{i,j}x^*_{ij}v_{ij}=\sum_j\max_i v_{ij}$ is the optimal welfare.
--
--   Consequently the welfare of the best responsive learning sequence tends to the optimal welfare as $T\to\infty$, for every instance. This shows that the formal welfare-hardness statement for Theorem 4.9 (where $c$ is chosen per sequence) reduces to estimating $\mathrm{OPT}(I)$, which is computable in polynomial time; see the companion theorem `AutobidInapprox.seq_welfare_hard_imp_opt_gap`.
--
--   **Formalization Note** The sequence keeps every autobidder at the floor $\max\{1,(1+\mu/2)m_{\mathrm{safe},i}\}$, raises zero-payment bidders to $M$ (once each, in a single "probe" round, or permanently when this never makes them pay), and takes $c=(\mu/2)/R$ with $R$ exceeding every finite value-to-payment ratio occurring in the sequence.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definitions 4.6-4.7 (pp. 20-21) and Theorem 4.9 (p. 22); the construction and proof are new on this platform, showing that Item 3 of Definition 4.7 with a sequence-dependent constant c does not restrict near-optimal welfare.

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox
theorem responsive_welfare_near_opt {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hM : 1 ≤ I.M) (μ : ℝ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∃ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ),
      I.IsResponsive T α β μ m x ∧
      (1 - (Fintype.card N : ℝ) / T) * I.optAllocWelfare ≤ I.seqWelfare T x := by sorry
end AutobidInapprox
