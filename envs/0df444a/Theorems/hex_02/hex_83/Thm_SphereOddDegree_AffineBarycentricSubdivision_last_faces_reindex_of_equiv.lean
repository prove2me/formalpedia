-- Prove2me | Theorems.hex_02.hex_83.Thm_SphereOddDegree_AffineBarycentricSubdivision_last_faces_reindex_of_equiv
-- name    : SphereOddDegree.AffineBarycentricSubdivision.last_faces_reindex_of_equiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:15.274056+00:00
-- url     : https://prove2.me/theorems/02833c00-a2b6-491b-b357-7f20b42b9af2
-- title:
--   Affine Barycentric Subdivision: last faces reindex of equiv
-- statement:
--   A finite reindexing principle for the last faces.
--
--   In the barycentric subdivision proof, `α` is the set of permutations of
--   `Fin (n+2)` and `β` is the sigma type of a deleted boundary vertex and a
--   permutation of the remaining vertices. The equivalence is intended to be
--   `π ↦ (π last, lastFacePermutation π)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L97-L109
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L97-L109

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.last_faces_reindex_of_equiv
    {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (e : α ≃ β) (L : α → M) (Rhs : β → M)
    (h : ∀ a, L a = Rhs (e a)) :
    (∑ a : α, L a) = ∑ b : β, Rhs b := by sorry
