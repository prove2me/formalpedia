-- Prove2me | Theorems.hex_0e.hex_de.Thm_ScreeningFrontiers_finite_stage
-- name    : ScreeningFrontiers.finite_stage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:57:07.291415+00:00
-- url     : https://prove2.me/theorems/0ede1c0a-435d-5ccd-b82c-808180deae62
-- title:
--   Finite-type core of Theorems 1–3: downward sufficiency plus purification
-- statement:
--   Let $t_0 < \dots < t_{n-1}$ be types with masses $m_i \ge 0$ and nonincreasing weights $\lambda_i \ge 0$ satisfying $\sum m_i \lambda_i \le \sum m_i$. Let $(Y, \preceq)$ be a nonempty chain of allocations. Assume $v(y,\cdot)$ is nondecreasing for $y \in Y$ and has weakly increasing differences along $\preceq$, and that a measurable $\psi$ ranks $Y$ consistently with $\preceq$. Assume also $|v| \le V$ at these types.
--
--   Let lotteries $\beta_0, \dots, \beta_{n-1}$ on $Y$ be pairwise comparable in the stochastic dominance order $\preceq_{st}$ induced by $\preceq$. Write $v(\beta, t) = \mathbb E_{x \sim \beta}[v(x,t)]$. Suppose the stochastic mechanism $(\beta_i, p_i)$ satisfies all downward IC and IR constraints.
--
--   Then for every $\varepsilon > 0$ there is a deterministic mechanism $(y_i, q_i)$ with the following properties:
--
--   1. $y_i \in Y$ for all $i$;
--   2. it is IC and IR at all the types;
--   3. its indirect utilities lie in $[0, 2V]$ and $|q_i| \le 3V$;
--   4. its objective is within $\varepsilon$ of the original:
--   $$\sum_i m_i\bigl(\lambda_i (v(\beta_i,t_i) - p_i) + p_i\bigr) \le \sum_i m_i \bigl(\lambda_i (v(y_i,t_i) - q_i) + q_i\bigr) + \varepsilon .$$
--
--   These are Steps 2 and 3 of the proof strategy (generalized downward sufficiency followed by purification) for finitely many types.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 4 (Steps 2–3), pp. 22–27; Theorem 5 and Lemma 4

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_9a.hex_0d.Def_ScreeningFrontiers_Orders
import Definitions.hex_01.hex_81.Def_ScreeningFrontiers_GeneralizedFrontier
import Definitions.hex_30.hex_27.Def_ScreeningFrontiers_AdjLottery

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Finite-type core of the proof of Theorems 1–3** (arXiv:2602.20087v2, Steps 2–3 of
Section 4, pp. 22–27, for finitely many types). Types `t 0 < ⋯ < t (n-1)` carry masses `m i ≥ 0`
and nonincreasing welfare weights `lw i ≥ 0` with `∑ m lw ≤ ∑ m`. The allocations form a chain
`(Y, r)` on which `v` is nondecreasing in the type and has weakly increasing differences, and
`ψ` ranks `Y` consistently with `r`. A stochastic mechanism assigning lotteries `β i` on `Y`,
pairwise comparable in the stochastic dominance order `⪯st` induced by `r`, with payments `p i`,
satisfies all downward IC and IR constraints. Then for every `ε > 0` some deterministic IC and IR
mechanism `(y i, q i)` with allocations in `Y` attains the objective up to `ε`, with indirect
utilities in `[0, 2V]` and payments in `[−3V, 3V]` where `V` bounds `|v|`. -/
theorem finite_stage {X : Type*} [MeasurableSpace X]
    (n : ℕ) (t m lw : ℕ → ℝ) (ht : ∀ i j, i < j → j < n → t i < t j)
    (hm : ∀ i < n, 0 ≤ m i) (hlw0 : ∀ i < n, 0 ≤ lw i)
    (hlw : ∀ i j, i ≤ j → j < n → lw j ≤ lw i)
    (hsum : ∑ i ∈ Finset.range n, m i * lw i ≤ ∑ i ∈ Finset.range n, m i)
    (v : X → ℝ → ℝ) (Y : Set X) (hYne : Y.Nonempty) (r : X → X → Prop) (hr : IsTotalOn r Y)
    (V : ℝ) (hvB : ∀ x, ∀ i < n, |v x (t i)| ≤ V)
    (hvmeas : ∀ i < n, Measurable (fun x => v x (t i)))
    (hvmono : ∀ y ∈ Y, ∀ i j, i ≤ j → j < n → v y (t i) ≤ v y (t j))
    (hsid : ∀ y ∈ Y, ∀ y' ∈ Y, r y y' → ∀ i j, i ≤ j → j < n →
      v y' (t i) - v y (t i) ≤ v y' (t j) - v y (t j))
    (ψ : X → ℝ) (hψ : Measurable ψ) (hψr : ∀ y ∈ Y, ∀ y' ∈ Y, ψ y ≤ ψ y' → r y y')
    (hrψ : ∀ y ∈ Y, ∀ y' ∈ Y, r y y' → ψ y ≤ ψ y')
    (β : ℕ → Measure X) (hβ : ∀ i < n, IsLotteryOn Y (β i))
    (hβtot : ∀ i < n, ∀ j < n, stLE r Y (β i) (β j) ∨ stLE r Y (β j) (β i))
    (p : ℕ → ℝ)
    (hdic : ∀ i < n, ∀ j < i, lotteryValue v (β j) (t i) - p j ≤ lotteryValue v (β i) (t i) - p i)
    (hir : ∀ i < n, 0 ≤ lotteryValue v (β i) (t i) - p i)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (y : ℕ → X) (q : ℕ → ℝ), (∀ i < n, y i ∈ Y) ∧
      (∀ i < n, ∀ j < n, v (y j) (t i) - q j ≤ v (y i) (t i) - q i) ∧
      (∀ i < n, 0 ≤ v (y i) (t i) - q i) ∧ (∀ i < n, v (y i) (t i) - q i ≤ 2 * V) ∧
      (∀ i < n, |q i| ≤ 3 * V) ∧
      ∑ i ∈ Finset.range n, m i * (lw i * (lotteryValue v (β i) (t i) - p i) + p i) ≤
        ∑ i ∈ Finset.range n, m i * (lw i * (v (y i) (t i) - q i) + q i) + ε := by sorry

end ScreeningFrontiers
