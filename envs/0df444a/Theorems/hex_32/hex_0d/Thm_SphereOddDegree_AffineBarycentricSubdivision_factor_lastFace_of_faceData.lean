-- Prove2me | Theorems.hex_32.hex_0d.Thm_SphereOddDegree_AffineBarycentricSubdivision_factor_lastFace_of_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.factor_lastFace_of_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:21.4205+00:00
-- url     : https://prove2.me/theorems/320df0b3-37a9-5925-8a08-397e10f592e9
-- title:
--   Affine Barycentric Subdivision: factor last Face of face Data
-- statement:
--   The Affine Barycentric Subdivision construction uses the factor last Face of face Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L115-L132
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L115-L132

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

theorem SphereOddDegree.AffineBarycentricSubdivision.factor_lastFace_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    π = (extendLastPerm ρ).trans (insertLastPerm j) := by sorry
