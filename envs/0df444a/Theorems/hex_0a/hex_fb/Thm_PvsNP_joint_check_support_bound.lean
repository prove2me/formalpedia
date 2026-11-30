-- Prove2me | Theorems.hex_0a.hex_fb.Thm_PvsNP_joint_check_support_bound
-- name    : PvsNP.joint_check_support_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T21:22:41.189973+00:00
-- url     : https://prove2.me/theorems/0afb98da-5f5e-40c1-896f-9eb91c80e235
-- title:
--   Compound support bound for row and column checks with exempt rows
-- statement:
--   In a nonzero finite bit matrix, suppose each nonzero column has at least a ones and each nonzero row outside an exempt set of h rows has at least b ones. The total weight is at least the product of b and a minus h, with natural subtraction capped at zero.
-- source:
--   The local rigidity calculation for joint high moments and low-row fingerprints.

import Mathlib

theorem PvsNP.joint_check_support_bound {Row Col : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Row]
    (bits : Row → Col → Bool) (exempt : Finset Row) (minRows minCols : ℕ)
    (nonzero : ∃ r c, bits r c = true)
    (columns : ∀ c, (∃ r, bits r c = true) →
      minRows ≤ (Finset.univ.filter (fun r => bits r c = true)).card)
    (rows : ∀ r, r ∉ exempt → (∃ c, bits r c = true) →
      minCols ≤ (Finset.univ.filter (fun c => bits r c = true)).card) :
    (minRows - exempt.card) * minCols ≤
      ∑ r : Row, (Finset.univ.filter (fun c => bits r c = true)).card := by sorry
