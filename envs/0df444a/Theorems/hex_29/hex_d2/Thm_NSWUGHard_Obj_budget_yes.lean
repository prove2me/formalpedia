-- Prove2me | Theorems.hex_29.hex_d2.Thm_NSWUGHard_Obj_budget_yes
-- name    : NSWUGHard.Obj.budget_yes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:57:50.139624+00:00
-- url     : https://prove2.me/theorems/29d259e7-91f8-5c94-8dfc-1a9747a1ad66
-- title:
--   Budgeted welfare in the YES case of Theorem 4.1
-- statement:
--   If a Family 2 instance with $n$ agents satisfies the YES condition of Theorem 4.1 for $\varepsilon\in(0,1)$ and every budget is $3(1-\varepsilon)/n$, then some allocation has budgeted welfare at least $3(1-\varepsilon)$.
-- source:
--   arXiv:2605.27098v2 (Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture), proof of Theorem 1.2, p. 20

import Mathlib
import Definitions.hex_79.hex_2c.Def_NSWUGHard_Concrete

noncomputable section
open Classical

namespace NSWUGHard.Obj

/-- YES case of Theorem 1.2: with budgets `3(1−ε)/n`, a Family 2 YES instance has budgeted welfare
`3(1 − ε)`. -/
theorem budget_yes (ε : ℚ) (hε0 : 0 < ε) (hε1 : ε < 1) (I : Family2Instance)
    (h : fam2YesProp ε I) :
    ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      3 * (1 - (ε : ℝ)) ≤
        budgetedWelfare I.inst.realVal (fun _ => 3 * (1 - (ε : ℝ)) / (I.inst.n : ℝ)) X := by sorry

end NSWUGHard.Obj
