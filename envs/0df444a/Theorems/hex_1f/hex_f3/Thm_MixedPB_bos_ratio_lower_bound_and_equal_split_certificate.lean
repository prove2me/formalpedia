-- Prove2me | Theorems.hex_1f.hex_f3.Thm_MixedPB_bos_ratio_lower_bound_and_equal_split_certificate
-- name    : MixedPB.bos_ratio_lower_bound_and_equal_split_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:00:39.405968+00:00
-- url     : https://prove2.me/theorems/1ff374c7-1120-5d37-b5ea-9f8d11e85ad5
-- title:
--   BOS ratio is at least $1/|N_p|$, attained by equal split
-- statement:
--   This lemma gives a lower bound on the BOS selection ratio and shows when that bound is attained.
--
--   Let $p$ be a project with supporter set $N_p$, and let $(b_i)_{i\in N}$ be the current voter budgets. Recall that $p$ is $(\alpha,\rho)$-affordable in the Method of Equal Shares with Bounded Overspending (BOS) if $0<\alpha\le 1$, $\rho\ge 0$, and
--
--   $$
--   \alpha\cdot c(p)=\sum_{i\in N_p}\min\big(b_i,\ \alpha\rho\, c(p)\big).
--   $$
--
--   The lemma makes two claims.
--
--   1. Every certificate satisfies
--   $$
--   \frac{1}{|N_p|}\ \le\ \rho\ \le\ \frac{\rho}{\alpha}.
--   $$
--   So no project can be selected with ratio $\rho/\alpha$ below $1/|N_p|$.
--   2. If every supporter can pay an equal share, that is, $b_i\ge c(p)/|N_p|$ for all $i\in N_p$, then $p$ is $(1,1/|N_p|)$-affordable and attains this lower bound.
--
--   When the supporters can split the cost equally, BOS therefore offers $p$ at the best possible ratio, exactly as the Method of Equal Shares does. Fractional offers with $\alpha<1$ only become relevant when some supporter is too poor to pay an equal share.
--
--   **Formalization Note** `BOSAffordable` is from the definition module `Def_MixedPB_BOS`. Supporter sets are nonempty because of the instance's standing nonempty-support assumption.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending paragraph: (alpha, rho)-affordability alpha c(p) = sum min(b_i, alpha rho c(p)), minimizing rho/alpha)

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_ratio_lower_bound_and_equal_split_certificate {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (p : P) :
    (∀ α ρ, BOSAffordable I b p α ρ →
      1 / ((supporters I p).card : ℝ) ≤ ρ ∧ ρ ≤ ρ / α) ∧
    ((∀ i ∈ supporters I p, I.cost p / ((supporters I p).card : ℝ) ≤ b i) →
      BOSAffordable I b p 1 (1 / ((supporters I p).card : ℝ))) := by sorry

end MixedPB
