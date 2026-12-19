-- Prove2me | Theorems.hex_10.hex_fb.Thm_MixedPB_ejr_plus_represents_voters_with_project_within_share
-- name    : MixedPB.ejr_plus_represents_voters_with_project_within_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:04:49.124803+00:00
-- url     : https://prove2.me/theorems/10fb4262-9cc2-5527-896b-c3abfe809465
-- title:
--   EJR+ represents every voter who approves a project within the share αB/n
-- statement:
--   Let $I$ be a participatory-budgeting instance with $n$ voters and budget $B$, let $\alpha\in\mathbb R$, and let $W$ be an outcome that satisfies **$\alpha$-budget EJR+ up to any project** (Definition 3 of the source). Then:
--
--   1. every voter $i$ who approves some project $q$ with $c(q)\le\alpha B/n$ is represented, $A_i\cap W\neq\emptyset$;
--   2. consequently, the fraction of represented voters (Definition 16) is at least the fraction of such voters:
--   $$\frac{\bigl|\{\,i\in N : \exists q\in A_i,\ c(q)\le \alpha B/n\,\}\bigr|}{n}\ \le\ \frac{|\{i\in N : A_i\cap W\neq\emptyset\}|}{n}.$$
--
--   This turns every EJR+ guarantee into a representation guarantee. Examples are MES, which satisfies EJR+, and the mixed rules of Theorems 1–5, which satisfy $\alpha$-budget EJR+ for their available share $\alpha$. In the multiwinner setting with $\alpha B\ge n$, such an outcome represents every voter who approves at least one project.
--
--   **Formalization Note** EJR+ is the platform predicate `EJRPlus I α W` and the represented fraction is `representedFraction`. Only the singleton groups $N'=\{i\}$ of the EJR+ condition are used.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Definition 3 (EJR+ up to any project, alpha-budget form) and Definition 16 (fraction of represented voters).

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem ejr_plus_represents_voters_with_project_within_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (W : Finset P) (h : EJRPlus I α W) :
    (∀ i, ∀ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n → (I.approvals i ∩ W).Nonempty) ∧
    ((Finset.univ.filter fun i => ∃ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n).card : ℝ)
        / n ≤ representedFraction I W := by sorry

end MixedPB
