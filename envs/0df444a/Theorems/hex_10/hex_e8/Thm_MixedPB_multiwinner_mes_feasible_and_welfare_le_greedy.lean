-- Prove2me | Theorems.hex_10.hex_e8.Thm_MixedPB_multiwinner_mes_feasible_and_welfare_le_greedy
-- name    : MixedPB.multiwinner_mes_feasible_and_welfare_le_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:56:27.238572+00:00
-- url     : https://prove2.me/theorems/10e853b1-a954-59b5-82b1-97c656b79f9b
-- title:
--   In the multiwinner setting, MES is feasible and has at most the welfare of Greedy
-- statement:
--   Let $I$ be a **multiwinner** participatory-budgeting instance (Section 7.1 of the source: unit costs and an integer total budget $B$). Let $T$ be any outcome of Greedy (standard or with early stopping) with budget $B$ started from the empty set. Let $Q$ be any outcome of the **Method of Equal Shares** (MES), for an arbitrary common satisfaction function $\mu$, started from the empty set with equal voter budgets $B/n$. Then:
--
--   1. $Q$ is feasible: $c(Q)\le B$;
--   2. $Q$ has at most the utilitarian welfare of $T$:
--   $$\mathrm{sw}(Q)\le\mathrm{sw}(T),\qquad \mathrm{sw}(S)=\sum_{i\in N}c(S\cap A_i).$$
--
--   So, in the multiwinner setting, MES (with any satisfaction function, for example cost or cardinality satisfaction) never exceeds the welfare of Greedy. This welfare gap is what mixed rules such as $\mathrm{Greedy}\to\mathrm{MES}$ trade against proportionality.
--
--   **Formalization Note** MES outcomes are `IsMESOutcome I μ ∅ (fun _ => B/n) Q`, Greedy outcomes are `GreedyRun I B v ∅ T`, and the multiwinner assumption is `IsMultiwinnerInstance`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (MES, Greedy, utilitarian welfare) and Section 7.1 (multiwinner setting).

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner
import Definitions.hex_37.hex_f9.Def_MixedPB_MES
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem multiwinner_mes_feasible_and_welfare_le_greedy {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant)
    (T : Finset P) (hT : GreedyRun I I.budget v ∅ T)
    (μ : P → ℝ) (Q : Finset P) (hQ : IsMESOutcome I μ ∅ (fun _ => I.budget / n) Q) :
    costSet I Q ≤ I.budget ∧ welfare I Q ≤ welfare I T := by sorry

end MixedPB
