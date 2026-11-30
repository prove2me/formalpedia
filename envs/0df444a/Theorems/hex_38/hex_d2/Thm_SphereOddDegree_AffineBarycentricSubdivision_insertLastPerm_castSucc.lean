-- Prove2me | Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
-- name    : SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:43:48.579683+00:00
-- url     : https://prove2.me/theorems/38d299ae-0e3c-540c-a13b-f5515447b592
-- title:
--   Affine Barycentric Subdivision: insert Last Perm cast Succ
-- statement:
--   The Affine Barycentric Subdivision construction uses the insert Last Perm cast Succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L82-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L82-L87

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

theorem SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc {n : ℕ} (j : Fin (n + 2))
    (t : Fin (n + 1)) :
    insertLastPerm j (Fin.castSucc t) = j.succAbove t := by sorry
