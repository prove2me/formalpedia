-- Prove2me | Theorems.hex_26.hex_a1.Thm_MixedPB_greedy_rejection_witness
-- name    : MixedPB.greedy_rejection_witness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:31:04.081925+00:00
-- url     : https://prove2.me/theorems/26a148ab-4668-5b03-b926-41822c40bf92
-- title:
--   Why standard Greedy rejects a project
-- statement:
--   **Why standard Greedy rejects a project.**
--
--   Fix a PB instance with project costs $c(q)$ and supporter sets $N_q$, and a Greedy budget $B_G$. Standard Greedy starts from a set $S_0$ and repeatedly adds an affordable project with the largest number of supporters (ties broken arbitrarily), until no unselected project is affordable. Let $T$ be its final outcome.
--
--   For every project $p\notin T$ there is a set $P'$ with $S_0\subseteq P'\subseteq T$ such that
--
--   1. every project $q\in P'\setminus S_0$ has $|N_q|\ge|N_p|$, and
--   2. $c(P')+c(p)>B_G$.
--
--   This is the observation used in the proof of Theorem 3: "Greedy did not select $p$, which means that there exists $P_0'\subseteq P_0$ with $|N_{p'}|\ge|N_p|$ for all $p'\in P_0'$ and $c(P_0')+c(p)>B_1$". Take $S_0=\emptyset$, so that $T=P_0$ is the Greedy outcome. Note that Theorem 3 itself was found to be false as formalized (see the mission discussion); this step of its proof is correct.
--
--   **Formalization Note** Uses `GreedyRun` with the `standard` variant, `costSet`, and `supporters` from the platform definitions.
-- source:
--   arXiv:2606.23320v2, Appendix, proof of Theorem 3 (Greedy did not select p, which means that there exists P0' subset P0 with |N_p'| >= |N_p| and c(P0') + c(p) > B_1); Section 2 (Greedy)

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB

/-- Why standard Greedy rejects a project (proof of Theorem 3): for any run of standard Greedy
from `S₀` to `T` (any tie-breaking) and any project `p ∉ T`, there is a set `P'` with
`S₀ ⊆ P' ⊆ T` such that every project Greedy added in `P' \ S₀` has at least `|N_p|`
supporters and `c(P') + c(p) > B_G`. -/
theorem greedy_rejection_witness {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (S₀ T : Finset P)
    (h : GreedyRun I B_G .standard S₀ T) (p : P) (hp : p ∉ T) :
    ∃ P' : Finset P, S₀ ⊆ P' ∧ P' ⊆ T ∧
      (∀ q ∈ P' \ S₀, (supporters I p).card ≤ (supporters I q).card) ∧
      B_G < costSet I P' + I.cost p := by sorry

end MixedPB
