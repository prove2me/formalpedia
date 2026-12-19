-- Prove2me | Theorems.hex_01.hex_f1.Thm_MixedPB_standard_greedy_may_select_less_supported_project
-- name    : MixedPB.standard_greedy_may_select_less_supported_project
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:56:55.430418+00:00
-- url     : https://prove2.me/theorems/01f19145-3ed4-526a-9958-8dd4a24358bc
-- title:
--   Standard Greedy may select a less supported project
-- statement:
--   Standard Greedy, unlike Greedy with early stopping, may select a project with fewer supporters than a project it rejects.
--
--   There exist a participatory budgeting instance $I$, a budget $B$, an outcome $E$ of standard Greedy started from $\emptyset$ with budget $B$, and projects $p \in E$, $q \notin E$ with
--   $$
--   |N_p| < |N_q| .
--   $$
--
--   In the witness, $B = 5$. Project $q$ costs $6$ and has two supporters, and project $p$ costs $5$ and has one supporter. Standard Greedy skips the unaffordable $q$ and selects $p$.
--
--   This contrasts with `MixedPB.early_stopping_greedy_selected_support_dominates`: early-stopping Greedy never selects a project with fewer supporters than a rejected one. The paper's proof of Theorem 3 (Appendix A.2) relies on that support order, which is why the corrected statement of Theorem 3 (`MixedPB.theorem_3_greedy_equal_split_ejr_plus_two_v2`) takes the Greedy stage to stop early.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Greedy (Section 2, PDF p. 3) vs Greedy with early stopping (Section 3, PDF p. 6); proof of Theorem 3 (Appendix A.2)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

theorem standard_greedy_may_select_less_supported_project : ∃ (n : ℕ) (I : Instance n (Fin 2)) (B : ℝ) (E : Finset (Fin 2)) (p q : Fin 2),
    IsGreedyOutcome I .standard B ∅ E ∧ p ∈ E ∧ q ∉ E ∧
      (supporters I p).card < (supporters I q).card := by sorry

end MixedPB
