-- Prove2me | Theorems.hex_06.hex_71.Thm_MixedPB_seq_phragmen_equal_split_mixed_pjr_plus
-- name    : MixedPB.seq_phragmen_equal_split_mixed_pjr_plus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:11:01.737773+00:00
-- url     : https://prove2.me/theorems/06713a82-3ab7-560f-bb01-254baa6ac41d
-- title:
--   Adapted Seq-Phragmén (Equal-Split loads) satisfies $\alpha$-budget PJR+
-- statement:
--   This is the PJR+ guarantee for the paper's adaptation of Sequential Phragmén to pre-selected projects.
--
--   Let $I$ be an approval-based participatory budgeting instance with voters $N$ ($|N|=n$), approval sets $A_i$, supporter sets $N_q$, positive costs $c$, and budget $B$. Let $P_0$ be a pre-selected set, for example the outcome of Greedy with a greedy share. Following the paper, each voter starts with the Equal-Split load
--
--   $$
--   \pi_i=\sum_{q\in P_0\cap A_i}\frac{c(q)}{|N_q|}.
--   $$
--
--   Sequential Phragmén is then run from $P_0$ and these loads with total budget $c(P_0)+\alpha B$, where $\alpha\in\mathbb R$. Let $Q$ be any of its outcomes. Then for every nonempty group $N'\subseteq N$ and every project $p\notin Q$ approved by all members of $N'$,
--
--   $$
--   \frac{\alpha\,|N'|\,B}{n}\;<\;c\Big(\big\{q\in Q: q\in A_i\text{ for some }i\in N'\big\}\Big)+c(p).
--   $$
--
--   In other words, adapted Sequential Phragmén satisfies PJR+ up to any project for the budget $\alpha B$ it controls, whatever pre-selected set it is given. The paper presents this adaptation for its experiments without theoretical guarantees; this theorem supplies one.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 6.4 (adapted SeqPhragmen with Equal-Split initial budgets -sum_{p in A_i cap P0} c(p)/|N_p|) and Appendix E (Sequential Phragmen paragraph); PJR+ as in Brill & Peters (EC 2023)

import Definitions.hex_c9.hex_f7.Def_MixedPB_SeqPhragmen
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem seq_phragmen_equal_split_mixed_pjr_plus {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (hQ : IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (equalSplitPayment I P₀) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → ∀ p ∈ commonApproved I N' \ Q,
      α * (N'.card : ℝ) * I.budget / (n : ℝ)
        < costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p := by sorry

end MixedPB
