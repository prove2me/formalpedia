-- Prove2me | Theorems.hex_04.hex_3a.Thm_P06SharedRouteDagDegreeTwo
-- name    : P06SharedRouteDagDegreeTwo
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:23:31.00219+00:00
-- url     : https://prove2.me/theorems/043a48c4-8edb-538c-868e-89b8b7059fac
-- title:
--   Exact quadratic IPS source degree with a linear monomial bound for shared routing DAGs
-- statement:
--   Every finite binary routing DAG presented as a valid frontier schedule with $m$ instructions has an ordinary IPS refutation of source degree two with at most $6m+1$ monomials over $\mathbb F_2$. This degree is optimal even when Boolean slots and arbitrary nonlinear source polynomials are allowed. The schedule permits repeated queries, two paths to a common successor via XOR merging, copies and a root which is already a leaf. The size bound is relative to the explicit schedule, not to its path expansion.
-- source:
--   Shared binary routing by local gate balances, 11 December 2026; explicit schedule formulation and four-point degree obstruction.

import Definitions.hex_7d.hex_37.Def_P06RouteDag

theorem P06SharedRouteDagDegreeTwo : ∀ g : ActiveRoute.Network, ActiveRoute.Schedule 1 [0] g → ActiveRoute.Exact g := by sorry
