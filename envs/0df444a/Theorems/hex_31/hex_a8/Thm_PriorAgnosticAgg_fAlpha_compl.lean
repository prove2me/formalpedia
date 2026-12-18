-- Prove2me | Theorems.hex_31.hex_a8.Thm_PriorAgnosticAgg_fAlpha_compl
-- name    : PriorAgnosticAgg.fAlpha_compl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:49:50.757553+00:00
-- url     : https://prove2.me/theorems/31a86982-4996-538f-915d-f53aed3f7124
-- title:
--   $f_\alpha$ is symmetric under relabelling the outcome: $f_\alpha(1-x_1,1-x_2)=1-f_\alpha(x_1,x_2)$
-- statement:
--   Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, with the extended log-odds convention on the boundary of $[0,1]^2$. For every $\alpha\in\mathbb R$ and all reports $x_1,x_2\in[0,1]$,
--   $$f_\alpha(1-x_1,\,1-x_2)=1-f_\alpha(x_1,x_2).$$
--
--   In log-odds form, $\operatorname{logit}(1-p)=-\operatorname{logit}(p)$, so the identity says that $f_\alpha$ commutes with the reflection $\ell\mapsto-\ell$ of the log-odds scale. This is part of the sense in which Section 3.1 calls $f_\alpha$ a *symmetric* "tempered Bayes" rule. Relabelling the binary outcome $\omega\mapsto1-\omega$ reflects every report and the aggregate forecast in the same way, so the regret analysis is invariant under exchanging the roles of the two states.
--
--   **Formalization Note** On the boundary the identity also holds: it exchanges $0$ and $1$ and fixes the value $\tfrac12$ assigned to the probability-zero conflicting pair.
-- source:
--   arXiv:2604.24517v2, Definition 3.1 and the discussion following Eqn. (1), pp. 8-9 ('f_alpha can be viewed as a symmetric tempered Bayes rule')

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg
theorem fAlpha_compl (α : ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1) (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    fAlpha α (1 - x₁) (1 - x₂) = 1 - fAlpha α x₁ x₂ := by sorry
end PriorAgnosticAgg
