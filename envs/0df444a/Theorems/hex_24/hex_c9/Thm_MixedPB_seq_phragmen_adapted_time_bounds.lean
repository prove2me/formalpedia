-- Prove2me | Theorems.hex_24.hex_c9.Thm_MixedPB_seq_phragmen_adapted_time_bounds
-- name    : MixedPB.seq_phragmen_adapted_time_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:20.632992+00:00
-- url     : https://prove2.me/theorems/24c9b8d1-8811-5037-be72-e2af3dc91a0c
-- title:
--   Adapted Sequential Phragmén: affordability time bounds
-- statement:
--   Bounds on the affordability time in the adapted Sequential Phragmén rule.
--
--   Let $I$ be a participatory budgeting instance, let $\ell_i \ge 0$ be the voters' initial loads (computed from the payments for the pre-selected projects), and let $p$ be a project with supporters $N_p$. In the adaptation of Sequential Phragmén to pre-selected projects (Appendix E), project $p$ becomes affordable at the time $t$ solving
--   $$
--   \sum_{i \in N_p} \max(0, t - \ell_i) = c(p).
--   $$
--   For any such $t$:
--
--   1. $t \ge c(p)/|N_p|$: pre-existing loads never make a project affordable earlier than in the standard rule;
--   2. if every supporter's load is at most $L$, then $t \le L + c(p)/|N_p|$: loads delay affordability by at most the largest load;
--   3. if all supporters have load $0$, then $t = c(p)/|N_p|$, the affordability time of the standard Sequential Phragmén rule.
--
--   This reflects the paper's description of the adaptation: "the budget of a voter $i$ that already spent $\ell_i$ on pre-selected projects will not increase until time $t = \ell_i$", and such a voter cannot contribute before that time. The existence and uniqueness of $t$ is `MixedPB.seq_phragmen_adapted_time_exists_unique`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E 'Adapting Other Rules', paragraph 'Sequential Phragmén' (adapted affordability condition sum max(0, b_i - l_i) = c(p))

import Definitions.hex_83.hex_31.Def_MixedPB_Instance

set_option autoImplicit false

namespace MixedPB

theorem seq_phragmen_adapted_time_bounds {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (hℓ : ∀ i, 0 ≤ ℓ i) (p : P) (t : ℝ)
    (ht : ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p) :
    I.cost p / (supporters I p).card ≤ t ∧
    (∀ L : ℝ, (∀ i ∈ supporters I p, ℓ i ≤ L) → t ≤ L + I.cost p / (supporters I p).card) ∧
    ((∀ i ∈ supporters I p, ℓ i = 0) → t = I.cost p / (supporters I p).card) := by sorry

end MixedPB
