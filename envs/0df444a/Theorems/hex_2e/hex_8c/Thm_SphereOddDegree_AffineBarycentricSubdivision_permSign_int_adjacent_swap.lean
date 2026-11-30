-- Prove2me | Theorems.hex_2e.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_int_adjacent_swap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSign_int_adjacent_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:19:06.695186+00:00
-- url     : https://prove2.me/theorems/2e8c80f7-86d8-5d15-b4a9-32d4d3747059
-- title:
--   Affine Barycentric Subdivision: perm Sign int adjacent swap
-- statement:
--   Integer-valued version of `permSign_units_adjacent_swap`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L55-L62
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L55-L62

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
set_option autoImplicit true
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.permSign_int_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    ((Equiv.Perm.sign
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) : ℤˣ) : ℤ)
      = - ((Equiv.Perm.sign π : ℤˣ) : ℤ) := by sorry
