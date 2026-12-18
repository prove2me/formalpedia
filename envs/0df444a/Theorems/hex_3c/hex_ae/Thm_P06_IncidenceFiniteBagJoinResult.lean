-- Prove2me | Theorems.hex_3c.hex_ae.Thm_P06_IncidenceFiniteBagJoinResult
-- name    : P06_IncidenceFiniteBagJoinResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T12:03:36.303556+00:00
-- url     : https://prove2.me/theorems/3caeb919-7561-53b8-ae20-e36ce640d8bd
-- title:
--   Exact selector-consistent join for duplicate-free finite-bag edge splits
-- statement:
--   For any finite clause and variable bags, a selector assignment shared by both child tables, and native slot parameters zᵢ = −(xᵢ²+xᵢ), the tensor join of processing two edge streams represents the product of the child representations and the exact ordinary weight of their concatenation. If the source stream is Nodup, no incidence occurrence is in both child streams. This is a finite-bag no-forget edge/join identity only: it does not prove forget transitions, a complete nice-decomposition dynamic program, a compact IPS completeness theorem, or a polynomial bit-complexity bound.
-- source:
--   Standalone formalization using bundled two-state tensor and TensorSlotOperations source definitions; no platform theorem dependency.

import Definitions.hex_47.hex_04.Def_P06_IncidenceFiniteBagEdgeJoin

theorem P06_IncidenceFiniteBagJoinResult
    {R : Type*} [CommRing R] {Clause Variable : Type*}
    [Fintype Clause] [Fintype Variable]
    [DecidableEq Clause] [DecidableEq Variable]
    (bagClauses : Finset Clause) (bagVariables : Finset Variable)
    (x z : (↑bagVariables) → R)
    (hz : ∀ v, z v = -(x v * x v + x v))
    (A B : P06IncidenceFiniteBagEdgeJoin.FiniteBagTable
      (R := R) bagClauses bagVariables)
    (whole left right :
      List ((↑bagClauses) × (↑bagVariables) × Bool))
    (hsplit : left ++ right = whole) (hnodup : whole.Nodup)
    (selectors : (↑bagClauses) → Bool) :
    (IncidenceIPS.tensorRepresent x
      (IncidenceIPS.tensorTableJoin z
        (P06IncidenceFiniteBagEdgeJoin.processIncidenceEdges z A left)
        (P06IncidenceFiniteBagEdgeJoin.processIncidenceEdges z B right)
        selectors) =
      (IncidenceIPS.tensorRepresent x (A selectors) *
        P06IncidenceFiniteBagEdgeJoin.incidenceEdgeWeight x selectors whole) *
      IncidenceIPS.tensorRepresent x (B selectors)) ∧
    (∀ edge, edge ∈ left → edge ∈ right → False) := by sorry
