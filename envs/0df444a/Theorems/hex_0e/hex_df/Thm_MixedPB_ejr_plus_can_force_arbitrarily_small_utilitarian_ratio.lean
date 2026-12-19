-- Prove2me | Theorems.hex_0e.hex_df.Thm_MixedPB_ejr_plus_can_force_arbitrarily_small_utilitarian_ratio
-- name    : MixedPB.ejr_plus_can_force_arbitrarily_small_utilitarian_ratio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:06:53.089493+00:00
-- url     : https://prove2.me/theorems/0edf97eb-25a0-5663-b660-3c8994dc0a15
-- title:
--   EJR+ can force an arbitrarily small utilitarian ratio
-- statement:
--   The price of EJR+ in utilitarian welfare is unbounded.
--
--   For every $\varepsilon>0$ there is a participatory-budgeting instance $I$ with two voters, together with feasible outcomes $S_0$ and $S_{\mathrm{opt}}$, such that:
--
--   1. $S_0$ satisfies **EJR+ up to any project** (Definition 3 of the source), so EJR+ outcomes exist;
--   2. $\mathrm{sw}(S_{\mathrm{opt}})>0$;
--   3. every feasible outcome $S$ satisfying EJR+ up to any project has
--   $$\mathrm{sw}(S)\le\varepsilon\cdot\mathrm{sw}(S_{\mathrm{opt}}).$$
--
--   Here $\mathrm{sw}(S)=\sum_{i\in N}c(S\cap A_i)$ is utilitarian welfare and $c(S)\le B$ is feasibility.
--
--   So no rule that guarantees EJR+ up to any project, for example MES, can also guarantee any constant utilitarian ratio. This is the formal reason why the source combines a welfare-oriented rule (Greedy) with a proportional rule (MES) in a mixed rule rather than asking one rule for both.
--
--   **Formalization Note** EJR+ is `EJRPlus I 1 S`. The instance is the same as in the representation–welfare trade-off: budget $1$; voter $1$ approves a project of cost $1$ and a project of cost $\delta$; voter $2$ approves a project of cost $\delta$; $\delta=\min(\varepsilon/2,1/4)$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project) and Section 2 (utilitarian welfare, utilitarian ratio); motivates mixing Greedy with MES (Sections 1 and 3).

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_can_force_arbitrarily_small_utilitarian_ratio :
    ∀ ε : ℝ, 0 < ε → ∃ (I : Instance 2 (Fin 3)) (S₀ Sopt : Finset (Fin 3)),
      FeasibleAt I I.budget S₀ ∧ EJRPlus I 1 S₀ ∧
      FeasibleAt I I.budget Sopt ∧ 0 < welfare I Sopt ∧
      ∀ S, FeasibleAt I I.budget S → EJRPlus I 1 S →
        welfare I S ≤ ε * welfare I Sopt := by sorry

end MixedPB
