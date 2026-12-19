-- Prove2me | Theorems.hex_0a.hex_0c.Thm_MixedPB_available_share_le_gross_share
-- name    : MixedPB.available_share_le_gross_share
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:54:42.832617+00:00
-- url     : https://prove2.me/theorems/0a0c636c-f9d6-5153-8ede-89f332074f07
-- title:
--   Available share $\alpha_k\le B_k/B$, equality iff $P_{k-1}=\emptyset$
-- statement:
--   **The available budget share is at most the gross budget share.**
--
--   Let $I$ be a participatory-budgeting instance with budget $B>0$ and positive project costs. Consider a rule $R_k$ in a mixed voting rule with rule budget $B_k$, run after the earlier rules have selected $P_{k-1}$. Its available budget share (Definition 5) is
--
--   $$
--   \alpha_k=\frac{B_k-c(P_{k-1})}{B}.
--   $$
--
--   Then $\alpha_k\le B_k/B$, with equality if and only if $P_{k-1}=\emptyset$.
--
--   This is the remark after Definition 5: "The available budget share of $R_k$ is bounded from above by its 'gross' budget share $\frac{B_k}{B}\ge\alpha_k$ (with equality if and only if $P_{k-1}=\emptyset$)."
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 2, Definition 5 and the following paragraph, PDF p. 5: "The available budget share of R_k is bounded from above by its gross budget share B_k/B >= alpha_k (with equality if and only if P_{k-1} = emptyset)."

import Definitions.hex_e1.hex_b2.Def_MixedPB_AvailableShare

set_option autoImplicit false

namespace MixedPB

theorem available_share_le_gross_share {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_k α : ℝ) (pre : Finset P) (h : AvailableShare I B_k pre α) :
    α ≤ B_k / I.budget ∧ (α = B_k / I.budget ↔ pre = ∅) := by sorry

end MixedPB
