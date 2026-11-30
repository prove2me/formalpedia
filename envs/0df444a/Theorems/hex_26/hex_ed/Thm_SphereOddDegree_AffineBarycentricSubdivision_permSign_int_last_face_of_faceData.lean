-- Prove2me | Theorems.hex_26.hex_ed.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_int_last_face_of_faceData
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSign_int_last_face_of_faceData
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:03:13.65724+00:00
-- url     : https://prove2.me/theorems/26ede422-0f6d-51ae-8ce5-efc8fb8a07db
-- title:
--   Affine Barycentric Subdivision: perm Sign int last face of face Data
-- statement:
--   Integer-valued last-face sign identity.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L166-L173
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignLastFaceFinished.lean#L166-L173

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

theorem SphereOddDegree.AffineBarycentricSubdivision.permSign_int_last_face_of_faceData {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (j : Fin (n + 2))
    (ρ : Equiv.Perm (Fin (n + 1)))
    (hj : j = π (lastVertex n))
    (hρ : ∀ t : Fin (n + 1), j.succAbove (ρ t) = π (Fin.castSucc t)) :
    (((-1 : ℤˣ) ^ (n + 1)) * Equiv.Perm.sign π : ℤˣ) =
      (((-1 : ℤˣ) ^ j.val) * Equiv.Perm.sign ρ : ℤˣ) := by sorry
