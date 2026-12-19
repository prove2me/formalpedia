-- Prove2me | Theorems.hex_01.hex_6d.Thm_ChoresWMMS_ratio_gap_two_twelve
-- name    : ChoresWMMS.ratio_gap_two_twelve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:20:40.737805+00:00
-- url     : https://prove2.me/theorems/016d8a7b-8bc9-5eac-be0c-dab974941835
-- title:
--   The optimal universal WMMS ratio for chores lies in $[2,12]$
-- statement:
--   This is the headline conclusion of the paper (Abstract and Section 1.1, p. 3). The optimal universal approximation ratio for WMMS with chores lies in the interval $[2,12]$:
--
--   1. (upper bound, the 12-WMMS theorem of Section 4) every instance with finitely many agents of positive weight and finitely many items with nonnegative additive costs admits a $12$-WMMS allocation;
--   2. (lower bound, Theorem 4) for every $\beta<2$ there is an instance, with positive weights summing to $1$ and nonnegative costs, in which **no** allocation is $\beta$-WMMS.
--
--   Equivalently, the smallest $\rho$ such that every instance admits a $\rho$-WMMS allocation satisfies $2\le\rho\le12$. This improves the previous gap $[4/3,\,O(\log n)]$ to constants, and shows that no algorithm can guarantee better than $2$-WMMS.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Abstract; Section 1.1, p. 3 (12-WMMS algorithm; 'no algorithm can achieve a better than 2-approximate WMMS guarantee'); Theorem 4, p. 15.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

namespace ChoresWMMS

open Finset

theorem ratio_gap_two_twelve :
    (∀ (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
        (I : Instance N M), I.Valid → ∃ A : M → N, IsApproxWMMS I 12 A) ∧
    (∀ β : ℝ, β < 2 → ∃ (n m : ℕ) (_ : NeZero n) (I : Instance (Fin n) (Fin m)),
        I.Valid ∧ I.Normalized ∧ ∀ A : Fin m → Fin n, ¬ IsApproxWMMS I β A) := by sorry

end ChoresWMMS
