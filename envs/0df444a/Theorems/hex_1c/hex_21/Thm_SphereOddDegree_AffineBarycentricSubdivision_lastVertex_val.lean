-- Prove2me | Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
-- name    : SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:33.803138+00:00
-- url     : https://prove2.me/theorems/1c213f20-0c35-5a5c-87e4-1578852d1e97
-- title:
--   Affine Barycentric Subdivision: last Vertex val
-- statement:
--   The Affine Barycentric Subdivision construction uses the last Vertex val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L40-L40
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L40-L40

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic
import Definitions.hex_b1.hex_e0.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignLastFaceFinished
set_option autoImplicit true
open scoped BigOperators
open Equiv Equiv.Perm
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val (n : ℕ) : (lastVertex n).val = n + 1 := by sorry

attribute [defeq] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
