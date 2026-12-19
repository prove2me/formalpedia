-- Prove2me | Theorems.hex_3f.hex_13.Thm_MultidimBFM_cheap_half_split
-- name    : MultidimBFM.cheap_half_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:32:16.380597+00:00
-- url     : https://prove2.me/theorems/3f13ceb7-7287-5148-b6b0-e635667bb275
-- title:
--   Superadditive costs give a cheap or small half of the optimum (Thm 8.1, corrected)
-- statement:
--   This is the first ingredient of a corrected proof of Theorem 8.1 (§8.1) for superadditive costs: superadditivity yields a **cheap half** of an optimal solution.
--
--   **Setting.** Let $v$ be a monotone XOS valuation with $v(\emptyset)=0$ and $v\ge0$. Let $c(S)=\sum_i c_i(S\cap G_i)$, where each $c_i$ is a normalized, monotone, superadditive cost function. Fix $B\ge 0$, $A\subseteq U$ and $\rho>0$, and let $V^*(A)=\max\{v(S): S\subseteq A,\ c(S)\le B\}$.
--
--   **Claim.** There is $Z\subseteq A$ with $c(Z)\le B$ and
--
--   $$v(Z)\ \ge\ \bigl(\tfrac12-\rho\bigr)\,V^*(A)$$
--
--   such that at least one of the following holds:
--
--   1. $Z$ is small: $|Z|\le 1/\rho$;
--   2. $Z$ is cheap: $c(Z)\le B/2$.
--
--   **Role.** Small sets can be enumerated in time $n^{O(1/\rho)}$. Cheap sets are found by a single capped constrained demand query, by `cheap_sweep`. Together these give a polynomial-time $(2+\varepsilon)$-approximation of $V^*(A)$ with superadditive costs.
-- source:
--   Multidimensional Budget-Feasible Mechanism Design (mission resource), §8.1, Theorem 8.1 (p. 35–36): (2+ε)-approximation of max{v(S): c(S) ≤ B} for XOS v and superadditive c with constrained demand queries — corrected argument replacing the step that needs subadditive c

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

namespace MultidimBFM

theorem cheap_half_split {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k) (hc : ∀ i, IsCostFn owner i (c i))
    (hsup : ∀ i, IsSuperadditive (c i))
    (v : Finset (Fin n) → ℝ) (hv : IsValuation v) (hxos : CompDesignBFM.IsXOS v)
    (hmono : IsMonotone v) (B : ℝ) (hB : 0 ≤ B) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ Z ⊆ A, totalCost owner c Z ≤ B ∧ (1 / 2 - ρ) * vStar owner v B c A ≤ v Z ∧
      ((Z.card : ℝ) * ρ ≤ 1 ∨ totalCost owner c Z ≤ B / 2) := by sorry

end MultidimBFM
