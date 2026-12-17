-- Prove2me | Theorems.hex_46.hex_c0.Thm_ContractMechDesigner_theorem_3_1_part_ii
-- name    : ContractMechDesigner.theorem_3_1_part_ii
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:23:17.535641+00:00
-- url     : https://prove2.me/theorems/46c0b3b1-481a-53af-a91b-40959ace5d8a
-- title:
--   Theorem 3.1(ii): identical reward profiles, linear contracts are optimal
-- statement:
--   This is part (ii) of Theorem 3.1 (optimal contract characterization), in the corrected form of the mission goal.
--
--   Let $I$ be an admissible instance in which every agent has the same reward profile $\gamma_i\equiv\gamma$, and let $r=\sum_j\gamma_j$. Write $F_i$ for agent $i$'s contribution law, $\phi_i$ for its virtual value, and $U(t)$ for the principal's equilibrium payoff under the contract $t$. Then:
--
--   1. some linear contract $\alpha\in[0,1]$ is optimal: $U(t)\le U(\alpha\mathbf 1)$ for every $t\in\mathbb R^m_+$, and $U^*=\sup_tU(t)=U(\alpha\mathbf 1)$;
--   2. for every $\alpha\in[0,1]$,
--   $$U(\alpha\mathbf 1)=\sum_{i\in[n]}(1-\alpha)r\cdot\Pr_{w\sim F}\Big[\phi_i(w_i)\ge(1-\alpha)r,\ \phi_i(w_i)=\max_j\phi_j(w_j),\ \phi_j(w_j)<\phi_i(w_i)\ \forall j<i\Big],$$
--   where the maximum ranges over the agents whose virtual value is a real number.
--
--   This reduces contract design with identical reward profiles to choosing one number $\alpha\in[0,1]$.
--
--   **Formalization Note.** The factor $\phi_i(z_{\alpha,i})$ printed in the paper is replaced by $(1-\alpha)r$ and the event by the winner event, as explained in the mission goal; virtual values are evaluated only on `vvDomain`.
-- source:
--   Bai, Feng, Liu, Ma and Xiao, Contracting with a Mechanism Designer, arXiv:2507.12054v2, Theorem 3.1 part (ii), pp. 14–15 (PDF 15–16); proof in §C.2, pp. 33–36 (PDF 34–37). Corrected form as in the mission goal ContractMechDesigner.theorem_3_1.

import Mathlib
import Definitions.hex_47.hex_5f.Def_ContractMechDesigner_SingleItem
import Definitions.hex_0e.hex_01.Def_ContractMechDesigner_Model
import Definitions.hex_c1.hex_81.Def_ContractMechDesigner_OptimalMechanism

open MeasureTheory ProbabilityTheory Set

namespace ContractMechDesigner

theorem theorem_3_1_part_ii :
    ∀ {n m : ℕ} (I : Instance n m) (γ : Fin m → ℝ), Admissible I → (∀ i, gamma I i = γ) →
      (∃ α ∈ Icc (0 : ℝ) 1,
        (∀ t : Fin m → ℝ, IsContract t →
          principalUtility I t ≤ principalUtility I (linearContract m α)) ∧
        optimalPayoff I = principalUtility I (linearContract m α)) ∧
      ∀ α ∈ Icc (0 : ℝ) 1,
        principalUtility I (linearContract m α) =
          ∑ i, (1 - α) * (∑ j, γ j) *
            ((Measure.pi fun j => contribLaw I j)
              {w | w i ∈ vvDomain (contribLaw I i) ∧
                (1 - α) * (∑ j, γ j) ≤ virtualValue (contribLaw I i) (w i) ∧
                (∀ j, w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) ≤ virtualValue (contribLaw I i) (w i)) ∧
                (∀ j, j < i → w j ∈ vvDomain (contribLaw I j) →
                  virtualValue (contribLaw I j) (w j) < virtualValue (contribLaw I i) (w i))}).toReal := by sorry

end ContractMechDesigner
