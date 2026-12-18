-- Prove2me | Theorems.hex_3d.hex_77.Thm_NSWUGHard_theorem_3_4
-- name    : NSWUGHard.theorem_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:59.006292+00:00
-- url     : https://prove2.me/theorems/3d77670f-51df-56ce-83fa-755fffe2ff65
-- title:
--   Theorem 3.4 (Dictator Test) — completeness (1 − ε)/3^{R−1} and soundness 65/81 + ε
-- statement:
--   Let $\varepsilon\in(0,1)$. In Problem Instance Family 1, for every positive integer $R$ and every allocation $X$ in which $2\cdot3^{R-1}$ agents receive a large good, let $N'$ be the set of agents receiving no large good.
--
--   **Completeness.** If $f_X(x)=\mathbb 1\{x_i>0\}$ for some $i\in[R]$, there is an allocation $X'$ with $f_{X'}=f_X$ such that $v_u(X'_u)\ge(1-\varepsilon)/3^{R-1}$ for every $u\in N'$.
--
--   **Soundness.** There are an integer $d\ge1$ and $\tau>0$, depending only on $\varepsilon$ (not on $R$ or $X$), such that if $\mathrm{Inf}^{\le d}_i(f_X)\le\tau$ for all $i\in[R]$, then $\sum_{u\in N'}v_u(X_u)\le65/81+\varepsilon$.
--
--   Differences from the source:
--   - reading: "There exists a d > 0 and τ > 0 such that …" (after fixing the instance and X) → ∃ d ≥ 1 (an integer) and τ > 0 before ∀ R and ∀ X; reason: the proof (p. 12) takes d and τ from Theorem 2.6 applied to η'_ε and ε only, uniformly in R; with d, τ allowed to depend on R the clause would be vacuous (d = R, τ < 2/(9R))
--   - reading: "an allocation where 2·3^{R−1} agents receive a large good" → the number of agents receiving at least one large good equals 2·3^{R−1}; reason: literal; there are exactly 2·3^{R−1} large goods, so each such agent receives one
--   - generalization: ε is a small rational constant ε ∈ (0, 1) (Section 3 standing assumption, p. 10) → every real ε ∈ (0, 1); reason: rationality is never used; the rational case is a special case
--   - encoding: f_X : {0,1,2}^R → {0, 1} → real-valued function with values 0 and 1; reason: influences are defined for real functions
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Theorem 3.4, p. 11 (PDF 11)

import Mathlib
import Definitions.hex_33.hex_eb.Def_NSWUGHard_Family1
import Definitions.hex_96.hex_94.Def_NSWUGHard_Influence

noncomputable section
open Classical

namespace NSWUGHard

/-- **Theorem 3.4 (Dictator Test)** (arXiv:2605.27098v2, p. 11). Let `ε ∈ (0, 1)`. In Problem
Instance Family 1, for every `R ≥ 1` and every allocation `X` in which `2·3^{R−1}` agents receive
a large good, with `N'` the agents who receive none:
* Completeness: if `f_X(x) = 1{x_i > 0}` for some `i ∈ [R]`, there is an allocation `X'` with
  `f_{X'} = f_X` and `v_u(X'_u) ≥ (1 − ε)/3^{R−1}` for every `u ∈ N'`.
* Soundness: there are `d ≥ 1` and `τ > 0` (depending only on `ε`, not on `R` or `X`) such that
  if `Inf_i^{≤d}(f_X) ≤ τ` for all `i ∈ [R]`, then `Σ_{u∈N'} v_u(X_u) ≤ 65/81 + ε`. -/
theorem theorem_3_4 (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
        (largeRecipients X).card = 2 * 3 ^ (R - 1) →
        ∀ i : Fin R, (∀ x, fX X x = if 0 < x i then 1 else 0) →
        ∃ X' : Allocation (Agent1 R) (Good1 R), fX X' = fX X ∧
          ∀ u, u ∉ largeRecipients X →
            (1 - ε) / (3 : ℝ) ^ (R - 1) ≤ bundleValue (fam1Val R ε) X' u) ∧
    (∃ d : ℕ, 0 < d ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ R : ℕ, 0 < R → ∀ X : Allocation (Agent1 R) (Good1 R),
        (largeRecipients X).card = 2 * 3 ^ (R - 1) →
        (∀ i : Fin R, degInfluence (q := 2) (fX X) d i ≤ τ) →
        ∑ u ∈ Finset.univ.filter (fun u => u ∉ largeRecipients X),
            bundleValue (fam1Val R ε) X u ≤ 65 / 81 + ε) := by sorry

end NSWUGHard
