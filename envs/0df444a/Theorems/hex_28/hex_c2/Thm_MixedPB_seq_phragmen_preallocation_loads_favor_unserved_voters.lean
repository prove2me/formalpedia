-- Prove2me | Theorems.hex_28.hex_c2.Thm_MixedPB_seq_phragmen_preallocation_loads_favor_unserved_voters
-- name    : MixedPB.seq_phragmen_preallocation_loads_favor_unserved_voters
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:34:53.79611+00:00
-- url     : https://prove2.me/theorems/28c28dc1-a4f3-5d17-80c0-9b47701a79fc
-- title:
--   Sequential Phragmén: pre-allocation loads favour unserved voters
-- statement:
--   Initial loads from pre-allocation change the choices of [adapted Sequential Phragmén](p2m:definition/c9f7f970-47a6-54fd-8a96-13385d8ca219) in favour of voters not served by the pre-selected projects. This is the motivation for the adaptation in Appendix E.
--
--   Consider the instance with $n=2$ voters, budget $B=7/2$, and three projects:
--
--   | project | cost | supporters |
--   |---|---|---|
--   | $p_0$ | $2$ | voter $1$ |
--   | $a$ | $1$ | voter $1$ |
--   | $b$ | $3/2$ | voter $2$ |
--
--   Let $P_0=\{p_0\}$ be pre-selected. Only one of $a$ and $b$ fits into the remaining budget $3/2$. Compare two choices of initial loads:
--
--   1. **Zero loads** (the trivial adaptation, which ignores $P_0$): every outcome of adapted Sequential Phragmén from $P_0$ is $\{p_0,a\}$. Project $a$ is fully earned at time $1$, before $b$ at time $3/2$.
--   2. **Loads $\pi=(2,0)$** (voter $1$ paid the full cost of $p_0$, so $\sum_i\pi_i=c(P_0)$ and $\pi\ge0$): every outcome is $\{p_0,b\}$. Voter $1$ only starts earning at time $2$, so $a$ would be earned at time $3$, after $b$ at time $3/2$.
--
--   So accounting for the pre-selected projects through initial loads moves the remaining budget from voter $1$, who is already served by $p_0$, to the otherwise unserved voter $2$.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Sequential Phragmén' ('To account for a set of pre-selected projects, we can compute the initial loads of the voters using the first step of the pre-allocation methods defined in Section 4'); Section 3 trivial adaptation

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem seq_phragmen_preallocation_loads_favor_unserved_voters :
    ∃ (I : Instance 2 (Fin 3)) (P₀ : Finset (Fin 3)) (π : Fin 2 → ℝ),
      (∀ i, 0 ≤ π i) ∧ ∑ i, π i = costSet I P₀ ∧
      (∀ Pstar, IsSeqPhragmenOutcome I I.budget (fun _ => 0) P₀ Pstar → Pstar = {0, 1}) ∧
      (∀ Pstar, IsSeqPhragmenOutcome I I.budget π P₀ Pstar → Pstar = {0, 2}) ∧
      (∀ p ∈ P₀, supporters I p = {0}) ∧ supporters I 1 = {0} ∧ supporters I 2 = {1} := by sorry

end MixedPB
