-- Prove2me | Theorems.hex_03.hex_10.Thm_MixedPB_mes_and_seq_phragmen_first_choices_differ
-- name    : MixedPB.mes_and_seq_phragmen_first_choices_differ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:06:55.928739+00:00
-- url     : https://prove2.me/theorems/0310bda9-84e5-51e8-84e7-a8e532a7c323
-- title:
--   MES and Seq-Phragmén can differ at the first selection
-- statement:
--   The Method of Equal Shares and Sequential Phragmén, the two proportional rules compared in the paper, can disagree already at their first selection, when both start from their unmixed initial state: equal budgets $B/n$ for MES and zero loads for Seq-Phragmén.
--
--   Consider $n=3$ voters, budget $B=3$, and two projects:
--   1. $a$ of cost $1$, approved by all three voters;
--   2. $b$ of cost $\tfrac1{10}$, approved by voter $1$ only.
--
--   Then:
--   - MES (with cost satisfaction, all voters starting with $B/n=1$) can select $a$ at price $\rho=\tfrac13$, and *every* first MES selection is $a$. The project $b$ needs price $\rho\ge1$, since its single supporter must pay all of $c(b)$.
--   - Every first Seq-Phragmén purchase from zero loads is $b$. Its supporter earns $c(b)=\tfrac1{10}$ by time $\tfrac1{10}$, while $a$ is fully earned only at time $\tfrac13$.
--
--   MES prices projects per unit of satisfaction ($\rho$ = payment per unit of cost), which favours broad support. Seq-Phragmén prices them by the time to earn the cost, i.e. by cost per supporter, which favours cheap projects.
--
--   **Formalization Note** MES steps are `MESSelects I I.cost` from the state with no selected projects and budgets `I.budget / 3`. Seq-Phragmén first steps are described by the hypotheses of the `step` constructor of `SeqPhragmenRun` from zero loads and $S=\emptyset$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares) and Appendix E (Sequential Phragmén).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem mes_and_seq_phragmen_first_choices_differ :
    ∃ (I : Instance 3 (Fin 2)) (a b : Fin 2), a ≠ b ∧
      -- MES from equal budgets B/n selects only `a`
      (∃ ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ a ρ) ∧
      (∀ r ρ, MESSelects I I.cost ⟨∅, fun _ => I.budget / 3⟩ r ρ → r = a) ∧
      -- Seq-Phragmén from zero loads selects only `b`
      (∀ p t, phragmenEarned I (fun _ => 0) p t = I.cost p →
        (∀ q, AffordableAt I I.budget ∅ q → ∀ s < t,
          phragmenEarned I (fun _ => 0) q s < I.cost q) → p = b) := by sorry

end MixedPB
