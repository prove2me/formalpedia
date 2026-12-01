-- Prove2me | Theorems.hex_18.hex_15.Thm_BranchLiftAdditiveDegree_branch_lift_additive_degree
-- name    : BranchLiftAdditiveDegree.branch_lift_additive_degree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T12:27:02.751288+00:00
-- url     : https://prove2.me/theorems/18152ddf-2d08-563f-bb82-32a9644a3117
-- title:
--   Lifting restricted linear IPS certificates with additive degree
-- statement:
--   Work over F₂. Represent each CNF clause by its finite set of literals and its falsification polynomial, and include the Boolean axioms xᵢ²+xᵢ. Fix a set S of variables. Suppose that for every Boolean assignment to S, the restricted clause polynomials have a placeholder-linear IPS certificate of joint total degree at most d, whose polynomial coefficients use only variables outside S and whose Boolean-axiom coefficients at fixed variables vanish. Then the original clause polynomials have a placeholder-linear IPS certificate of joint total degree at most |S|+d. Both IPS identities are formal polynomial identities, and every original variable and every clause or Boolean-axiom placeholder has degree weight one. This is a degree bound and does not assert a polynomial-size search for the branch certificates.
-- source:
--   P06 candidate event P06:362; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_2e.hex_7e.Def_BranchLiftAdditiveDegree

theorem BranchLiftAdditiveDegree.branch_lift_additive_degree : BranchLiftAdditiveDegree.FullStatement := by sorry
