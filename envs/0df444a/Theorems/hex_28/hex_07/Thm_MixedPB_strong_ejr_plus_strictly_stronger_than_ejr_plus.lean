-- Prove2me | Theorems.hex_28.hex_07.Thm_MixedPB_strong_ejr_plus_strictly_stronger_than_ejr_plus
-- name    : MixedPB.strong_ejr_plus_strictly_stronger_than_ejr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:16.692487+00:00
-- url     : https://prove2.me/theorems/2807f78b-4dd1-58f7-8521-5eda1b70ac65
-- title:
--   Strong EJR+ is strictly stronger than EJR+ (cost satisfaction)
-- statement:
--   Under cost satisfaction ($\mu(p)=c(p)$ for every project $p$), $\alpha$-budget Strong EJR+ up to any project is a **strictly** stronger requirement than $\alpha$-budget EJR+ up to any project.
--
--   Section 7.2 of the paper observes that, for cost satisfaction, the Strong EJR+ condition of Skowron is "a strengthening of $\alpha$-budget EJR+ up to any project". This theorem shows that the strengthening is proper. There is an instance with $n=2$ voters, budget $B=2$, and two projects:
--
--   1. a project $q$ of cost $c(q)=1$ approved by both voters;
--   2. a project $p$ of cost $c(p)=\tfrac12$ approved only by voter $1$.
--
--   For the outcome $P^*=\{q\}$ and every parameter $\alpha$ with
--   $$
--   1\le\alpha<\tfrac32,
--   $$
--   the outcome satisfies $\alpha$-budget EJR+ up to any project but violates $\alpha$-budget Strong EJR+ up to any project, with the satisfaction function $\mu=c$.
--
--   The violation comes from the group $N'=N$ of both voters, which does not commonly approve $p$ (it only meets $N_p$). Strong EJR+ also constrains such groups, whereas EJR+ only constrains groups that commonly approve the missing project.
--
--   **Formalization Note** EJR+ is `EJRPlus` (Definition 3) and Strong EJR+ is `StrongEJRPlus` (Definition 11), instantiated with the general satisfaction structure whose satisfaction function is the cost function.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 7.2 (General Satisfaction Functions), remark after Definition 11: for cost satisfaction Strong EJR+ is a strengthening of alpha-budget EJR+ up to any project; this theorem shows the strengthening is strict.

import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem strong_ejr_plus_strictly_stronger_than_ejr_plus :
    ∃ (I : Instance 2 (Fin 2)) (Pstar : Finset (Fin 2)),
      ∀ α : ℝ, 1 ≤ α → α < 3 / 2 →
        EJRPlus I α Pstar ∧ ¬ StrongEJRPlus I ⟨I.cost, I.cost_pos⟩ α Pstar := by sorry

end MixedPB
