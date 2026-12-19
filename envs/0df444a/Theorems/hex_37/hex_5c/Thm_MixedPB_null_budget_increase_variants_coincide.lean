-- Prove2me | Theorems.hex_37.hex_5c.Thm_MixedPB_null_budget_increase_variants_coincide
-- name    : MixedPB.null_budget_increase_variants_coincide
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T20:46:06.163794+00:00
-- url     : https://prove2.me/theorems/375c5956-9ecc-5848-bd49-6700b1c26f65
-- title:
--   Null: the three budget-increase variants coincide
-- statement:
--   For the Null pre-allocation method, the three budget-increase variants of Appendix D coincide.
--
--   Let $I$ be a participatory-budgeting instance with budget $B$ and $n$ voters, let $\alpha\ge0$ and $\beta\ge0$, and let $x\in\mathbb N$. Take Null payments $\pi\equiv0$. Let $b$ be the rebalanced profile at share $\alpha$, and let $b^x_i=b_i+\frac{x\beta}{n}$ be the ex-post profile. Then $b^x$ is also:
--
--   1. the intermediate profile: a rebalanced profile for the payments $\pi\equiv0$ at the increased share $\alpha^x=\alpha+\frac{x\beta}{B}$;
--   2. the ex-ante profile: a pre-allocation profile (Definition 7) at share $\alpha^x$ with the Null payments.
--
--   Indeed, every voter receives exactly $\alpha^xB/n$ in each variant. This is why Appendix D's distinction between the variants matters only for methods with non-zero payments, such as Value-Based.
--
--   **Formalization Note** Uses `IsExPostIncrease`, `IsIntermediateIncrease`, `IsExAnteIncrease` from `Def_MixedPB_BudgetIncrease`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix D (ex-ante, intermediate and ex-post budget-increase variants), Method 1 (Null); arXiv 2606.23320v2

import Definitions.hex_26.hex_7b.Def_MixedPB_BudgetIncrease

set_option autoImplicit false

open MixedPB

namespace MixedPB

theorem null_budget_increase_variants_coincide {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (α β : ℝ) (x : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (b bx : Fin n → ℝ)
    (hpost : IsExPostIncrease I P₀ α β x (fun _ => 0) b bx) :
    IsIntermediateIncrease I P₀ α β x (fun _ => 0) bx ∧
      IsExAnteIncrease I P₀ α β x (fun _ => 0) bx := by sorry

end MixedPB
