-- Prove2me | Theorems.hex_0d.hex_d9.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixVertex_comp
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:45.722887+00:00
-- url     : https://prove2.me/theorems/0dd9a7b2-759d-5371-b21d-f71bc498d380
-- title:
--   Affine Barycentric Subdivision: prefix Vertex comp
-- statement:
--   Naturality of the construction under postcomposition of the vertex
--   permutation. This is a lightweight bookkeeping lemma useful when comparing
--   adjacent permutation summands later.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L124-L128
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineBarycentricSubdivision.lean#L124-L128

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic
import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixVertex_comp (n : ℕ) (π τ : Equiv.Perm (Fin (n + 1)))
    (k : Fin (n + 1)) :
    prefixVertex n (τ.trans π) k = fun i => π (prefixVertex n τ k i) := by sorry
