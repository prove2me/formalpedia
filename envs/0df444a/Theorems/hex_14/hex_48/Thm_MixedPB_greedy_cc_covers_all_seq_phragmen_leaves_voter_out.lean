-- Prove2me | Theorems.hex_14.hex_48.Thm_MixedPB_greedy_cc_covers_all_seq_phragmen_leaves_voter_out
-- name    : MixedPB.greedy_cc_covers_all_seq_phragmen_leaves_voter_out
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:32:46.371926+00:00
-- url     : https://prove2.me/theorems/1448e4ff-091d-52aa-ae12-89440ff2de9a
-- title:
--   Greedy-CC covers every voter where Sequential Phragmén leaves one out
-- statement:
--   Greedy Chamberlin–Courant and Sequential Phragmén start with the same choices from the empty outcome, yet they can end with opposite representation properties on the same instance.
--
--   Consider $n=3$ voters and budget $B=21/10$. Voters $1$ and $2$ approve projects $a$ and $b$ (cost $1$ each), and voter $3$ approves project $c$ (cost $11/10$). Then, under every tie-breaking:
--   1. Greedy-CC from $\emptyset$ has an outcome, and every Greedy-CC outcome represents every voter.
--   2. Sequential Phragmén from $\emptyset$ with zero loads has an outcome, and in every outcome voter $3$ approves no selected project.
--
--   Both rules first buy $a$ or $b$, since those have the best supporters-to-cost ratio. Afterwards Greedy-CC ignores the already represented voters $1$ and $2$ and buys $c$. Sequential Phragmén instead compares loads: the supporters of the remaining duplicate project earn its cost at time $1$, before voter $3$ earns $c$ at time $11/10$. Buying the duplicate leaves too little money for $c$. Here $c$ costs more than voter $3$'s fair share $B/n=7/10$, so the outcome does not violate Phragmén's proportionality guarantees. It shows that the two rules optimize different objectives (coverage versus balanced loads), which matters when choosing the rule to mix with Greedy (Section 6.4).
--
--   **Formalization Note** The runs are `GreedyCCRun I I.budget ∅ T` and `SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T`. Voter $3$ is `2 : Fin 3` and project $c$ is `2 : Fin 3`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Greedy Chamberlin-Courant, Sequential Phragmén) and Section 6.4 (Mixing Other Rules).

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem greedy_cc_covers_all_seq_phragmen_leaves_voter_out :
    ∃ (I : Instance 3 (Fin 3)),
      (∃ T, GreedyCCRun I I.budget ∅ T) ∧
      (∀ T, GreedyCCRun I I.budget ∅ T → ∀ i, (I.approvals i ∩ T).Nonempty) ∧
      (∃ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T) ∧
      (∀ ℓf T, SeqPhragmenRun I I.budget (fun _ => 0) ∅ ℓf T → I.approvals 2 ∩ T = ∅) := by sorry

end MixedPB
