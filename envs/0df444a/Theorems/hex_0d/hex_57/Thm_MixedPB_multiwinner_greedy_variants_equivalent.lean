-- Prove2me | Theorems.hex_0d.hex_57.Thm_MixedPB_multiwinner_greedy_variants_equivalent
-- name    : MixedPB.multiwinner_greedy_variants_equivalent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:53:44.089942+00:00
-- url     : https://prove2.me/theorems/0d57e994-0d23-5f26-8b22-4186acb50b69
-- title:
--   Multiwinner: standard and early-stopping Greedy coincide
-- statement:
--   **In multiwinner instances the two Greedy variants coincide.**
--
--   Let $I$ be a multiwinner instance, so every project has cost $c(p)=1$. Fix a Greedy budget $B_G$ and an initial set $P_0$. Standard Greedy repeatedly adds an affordable unselected project with the largest number of supporters, and stops when no project is affordable. Greedy with early stopping repeatedly considers an unselected project with the largest number of supporters, adds it if it is affordable, and stops as soon as it is not. For every set $P^*$, and under arbitrary tie-breaking,
--
--   $$
--   P^* \text{ is a possible outcome of standard Greedy from } P_0
--   \iff
--   P^* \text{ is a possible outcome of early-stopping Greedy from } P_0 .
--   $$
--
--   This is the statement in Section 7.1 that "both of our adaptations of Greedy from Section 3, with and without early stopping, are equivalent in the multiwinner setting".
--
--   **Formalization Note** Only unit costs are used. With unit costs, from a current set $S$ either every unselected project is affordable ($c(S)+1\le B_G$) or none is, so the two run relations take the same steps and stop at the same sets.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, Section 7.1, PDF p. 17: "Both of our adaptations of Greedy from Section 3, with and without early stopping, are equivalent in the multiwinner setting".

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b7.hex_c3.Def_MixedPB_Multiwinner

set_option autoImplicit false

namespace MixedPB

theorem multiwinner_greedy_variants_equivalent {n : ℕ} {P : Type*} [Fintype P]
    [DecidableEq P] (I : Instance n P) (hI : IsMultiwinnerInstance I) (B_G : ℝ)
    (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B_G P₀ Pstar ↔
      IsGreedyOutcome I .earlyStopping B_G P₀ Pstar := by sorry

end MixedPB
