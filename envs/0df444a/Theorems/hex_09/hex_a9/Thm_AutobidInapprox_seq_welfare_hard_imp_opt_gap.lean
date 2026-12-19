-- Prove2me | Theorems.hex_09.hex_a9.Thm_AutobidInapprox_seq_welfare_hard_imp_opt_gap
-- name    : AutobidInapprox.seq_welfare_hard_imp_opt_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:27:55.293809+00:00
-- url     : https://prove2.me/theorems/09a96586-e058-5da3-abf4-0a7334670909
-- title:
--   SeqWelfareHard reduces to an optimal-welfare gap problem
-- statement:
--   Let $\rho\in\mathbb R$, $\alpha,\beta>0$ and $0<\mu<1$. If the formal welfare-hardness statement `SeqWelfareHard ρ α β μ` holds (it is NP-hard, for a fixed threshold $s>0$, to distinguish instances admitting, for every $T\ge1$, an $(\alpha,\beta,\mu)$-approximate responsive learning sequence of average welfare at least $\max(1,\rho)\,s$ from instances where every such sequence has average welfare below $s$), then for the same $s>0$ the promise problem
--
--   $$
--   \mathrm{YES}=\{I:\ \max(1,\rho)\,s\le \mathrm{OPT}(I)\},\qquad \mathrm{NO}=\{I:\ \mathrm{OPT}(I)\le s\}
--   $$
--
--   on valid plain instances is NP-hard, where $\mathrm{OPT}(I)=\sum_j\max_i v_{ij}$ is the optimal welfare.
--
--   Since $\mathrm{OPT}(I)$ is computable exactly in polynomial time, for $\rho>1$ the latter promise problem is decidable in polynomial time, so the hypothesis implies $\mathrm{P}=\mathrm{NP}$. This explains why Theorem 4.9 as formalized (with the constant $c$ of Definition 4.7, Item 3, chosen per sequence) cannot be proved: the paper's hardness relies on $c$ being a fixed constant.
--
--   **Formalization Note** The YES direction uses that sequence welfare never exceeds optimal welfare; the NO direction uses `AutobidInapprox.responsive_welfare_near_opt`.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Definitions 4.6-4.7 (pp. 20-21) and Theorem 4.9 (p. 22); the construction and proof are new on this platform, showing that Item 3 of Definition 4.7 with a sequence-dependent constant c does not restrict near-optimal welfare.

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems

noncomputable section
open Classical

namespace AutobidInapprox
theorem seq_welfare_hard_imp_opt_gap (ρ α β μ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (h : SeqWelfareHard ρ α β μ) :
    ∃ s : ℝ, 0 < s ∧ PromiseNPHard
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ max 1 ρ * s ≤ c.inst.optAllocWelfare}
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ c.inst.optAllocWelfare ≤ s} := by sorry
end AutobidInapprox
