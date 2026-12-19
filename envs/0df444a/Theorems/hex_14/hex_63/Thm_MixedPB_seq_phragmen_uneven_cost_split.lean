-- Prove2me | Theorems.hex_14.hex_63.Thm_MixedPB_seq_phragmen_uneven_cost_split
-- name    : MixedPB.seq_phragmen_uneven_cost_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T05:12:57.072459+00:00
-- url     : https://prove2.me/theorems/14636184-2d2c-55b0-aada-5245731e8917
-- title:
--   Sequential Phragmén need not split project costs evenly
-- statement:
--   Sequential Phragmén need not split the cost of a project evenly among its supporters, even when an even split would be affordable for all of them.
--
--   Consider two voters $N=\{0,1\}$ and two projects $p_0,p_1$ with costs $c(p_0)=\tfrac12$ and $c(p_1)=2$ and budget $B=\tfrac52$. Voter $0$ approves both projects and voter $1$ approves only $p_1$, so $N_{p_0}=\{0\}$ and $N_{p_1}=\{0,1\}$. Run (adapted) Sequential Phragmén with budget $B$, no pre-selected projects and all initial loads $0$ (this is the original rule).
--
--   Then the rule has an outcome, and **every** run of the rule (whatever the tie-breaking) ends with the outcome $\{p_0,p_1\}$ and the final loads
--
--   $$
--   \ell_0 = \ell_1 = \tfrac54 .
--   $$
--
--   Since voter $1$ approves only $p_1$ and starts with load $0$, the load $\tfrac54$ is exactly what voter $1$ paid for $p_1$; voter $0$ paid the remaining $2-\tfrac54=\tfrac34$ of it (after paying $\tfrac12$ for $p_0$). So the cost of $p_1$ is split $\tfrac34$ / $\tfrac54$ rather than evenly ($1$ / $1$), even though both voters could have afforded the equal share.
--
--   This illustrates the remark in Section 6.4 ("Mixing Other Rules") of the paper that Sequential Phragmén "does not prioritize splitting project costs evenly among supporters": it equalizes loads, not per-project payments, so voters who have already been served pay less for later projects.
--
--   **Formalization Note** The statement fixes the instance up to the displayed data (supporter sets, costs, budget) and quantifies over all runs of the run relation `SeqPhragmenRun` from loads $0$ and the empty set.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 Mixing Other Rules (remark: SeqPhragmen does not prioritize splitting project costs evenly among supporters) and Appendix E (Sequential Phragmen paragraph)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen

open MixedPB

namespace MixedPB

theorem seq_phragmen_uneven_cost_split :
    ∃ I : Instance 2 (Fin 2),
      supporters I 0 = {0} ∧ supporters I 1 = {0, 1} ∧
      I.cost 0 = 1 / 2 ∧ I.cost 1 = 2 ∧ I.budget = 5 / 2 ∧
      (∃ ℓf Q, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf Q) ∧
      ∀ ℓf Q, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf Q →
        Q = {0, 1} ∧ ℓf 0 = 5 / 4 ∧ ℓf 1 = 5 / 4 := by sorry

end MixedPB
