-- Prove2me | Theorems.hex_3f.hex_ef.Thm_MixedPB_bos_fails_alpha_ejr_plus_for_every_alpha
-- name    : MixedPB.bos_fails_alpha_ejr_plus_for_every_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T02:30:14.996206+00:00
-- url     : https://prove2.me/theorems/3fef7300-071f-578c-a954-a7715128bb2b
-- title:
--   BOS fails $\alpha$-EJR+ up to any project for every $\alpha > 0$
-- statement:
--   [The Method of Equal Shares with Bounded Overspending](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) gives **no** $\alpha$-EJR+ up to any project guarantee for any $\alpha>0$, even with standard equal initial budgets $B/n$ and no pre-selected projects. This strengthens the claim of Section 6.4 that BOS does not satisfy EJR+X, which is the case $\alpha=1$.
--
--   For every $\alpha>0$ there is a PB instance $I$ on which BOS has an outcome, and every outcome $Q$ violates $\alpha$-EJR+ up to any project. That is, for some nonempty group $N'$ and some project $p\notin Q$ approved by all of $N'$,
--
--   $$
--   c(A_i\cap Q)+c(p)\le\alpha\,\frac{|N'|\,B}{n}\qquad\text{for every } i\in N'.
--   $$
--
--   **The instances.** Let $\varepsilon=\min(\alpha,1)$, $n=3$, $B=3$, so every voter starts with budget $1$. Voters $1,2$ approve $p_0$ with cost $3-\varepsilon/2$; voter $3$ approves $q$ with cost $\varepsilon$.
--
--   - Project $p_0$ is $(\alpha,\rho)$-affordable with $(\alpha,\rho)=\bigl(2/(3-\varepsilon/2),\,1/2\bigr)$, so its supporters are charged $\rho\,c(p_0)>1$ each. Its ratio is $\rho/\alpha=(3-\varepsilon/2)/4<1$.
--   - Project $q$ only admits pairs with $\rho/\alpha\ge1$.
--
--   So BOS overspends on $p_0$, after which $q$ no longer fits ($3-\varepsilon/2+\varepsilon>3$). Voter $3$ alone certifies the violation: $0+\varepsilon\le\alpha\cdot\frac{1\cdot3}{3}$.
--
--   The overspending that makes BOS nearly exhaustive can thus leave a voter group with no representation at all, whatever $\alpha>0$ is. Compare [GreedyCC](p2m:theorem/83637198-3c34-569b-a00e-a2f8662650b3), which fails in the same strong sense, and [Sequential Phragmén](p2m:theorem/751cab77-44e4-5338-a522-69563de3a83b), which fails for every $\alpha>1/2$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 'Mixing Other Rules' ('As none of the above rules satisfy EJR+X ...'), quantitative strengthening; Appendix E paragraph 'Method of Equal Shares with Bounded Overspending'

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

open MixedPB

namespace MixedPB

theorem bos_fails_alpha_ejr_plus_for_every_alpha (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → ¬ EJRPlus I α Q := by sorry

end MixedPB
