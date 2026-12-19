-- Prove2me | Theorems.hex_44.hex_b3.Thm_MixedPB_equal_split_ne_value_based_after_standard_greedy
-- name    : MixedPB.equal_split_ne_value_based_after_standard_greedy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:04:36.987289+00:00
-- url     : https://prove2.me/theorems/44b3c7b8-35db-5326-a48e-1040a0abf228
-- title:
--   Equal-Split ≠ Value-Based after standard Greedy (counterexample)
-- statement:
--   The Section 6.3 observation that Equal-Split and Value-Based coincide requires **Greedy with early stopping**: for the standard (exhaustive) Greedy rule the two pre-allocation methods can differ.
--
--   There is a participatory budgeting instance $I$ (two voters, two projects), a Greedy budget $B_{\mathrm G}$, an MES budget $B_{\mathrm{MES}}$ and a set $P_0$ such that:
--
--   1. $P_0$ is an outcome of the standard Greedy rule $\mathrm{Greedy}(B_{\mathrm G},\emptyset)$;
--   2. $v^*$ is the threshold value of $P_0$ under $B_{\mathrm{MES}}$, with cost satisfaction;
--   3. the Value-Based and Equal-Split payment profiles for $P_0$ differ.
--
--   Concretely, take voters $N=\{1,2\}$ and projects $q,p$ with
--
--   $$
--   c(q)=10,\quad N_q=\{1,2\},\qquad c(p)=1,\quad N_p=\{1\},
--   $$
--
--   and $B_{\mathrm G}=1$, $B_{\mathrm{MES}}=20$. Standard Greedy cannot afford the more popular project $q$, so it skips it and selects $P_0=\{p\}$. The project $q$ is then threshold-eligible with value $v(q)=2$, so $v^*=2>|N_p|=1$. Voter $1$ pays $c(p)/\max(1,2)=1/2$ under Value-Based but $c(p)/|N_p|=1$ under Equal-Split.
--
--   This complements [the coincidence result for early stopping](p2m:theorem/c5871e9a-7607-55e2-aba8-b6b0cda0a05f) and shows that its hypothesis cannot be dropped.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Section 6.3 (PDF p. 15): observation that Equal-Split and Value-Based coincide when P0 is chosen by Greedy with early stopping; this shows the early-stopping hypothesis is needed

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB

theorem equal_split_ne_value_based_after_standard_greedy :
    ∃ (I : Instance 2 (Fin 2)) (B_G B_MES : ℝ) (P₀ : Finset (Fin 2)) (vstar : ℝ),
      IsGreedyOutcome I .standard B_G ∅ P₀ ∧
      IsThresholdValue I I.cost B_MES P₀ vstar ∧
      valueBasedPayment I I.cost P₀ vstar ≠ equalSplitPayment I P₀ := by sorry

end MixedPB
