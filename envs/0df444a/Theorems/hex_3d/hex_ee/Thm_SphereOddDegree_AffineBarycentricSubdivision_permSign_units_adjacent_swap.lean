-- Prove2me | Theorems.hex_3d.hex_ee.Thm_SphereOddDegree_AffineBarycentricSubdivision_permSign_units_adjacent_swap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.permSign_units_adjacent_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:20.787168+00:00
-- url     : https://prove2.me/theorems/3dee888e-885f-51c5-a189-79dc50b7fe25
-- title:
--   Affine Barycentric Subdivision: perm Sign units adjacent swap
-- statement:
--   Unit-valued sign identity for left composition by the adjacent transposition
--   swapping `i` and `i+1`.
--
--   The order is chosen to match the affine internal-swap lemma, where the swapped
--   permutation is written
--
--   `(Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L34-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/PermSignAdjacentSwap.lean#L34-L52

import Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
import Mathlib.GroupTheory.Perm.Sign
import Definitions.hex_9f.hex_72.Def_NRR_OddSphereDegree_AlgebraicTopology_PermSignAdjacentSwap
set_option autoImplicit true
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.permSign_units_adjacent_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) :
    Equiv.Perm.sign
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π)
      = - Equiv.Perm.sign π := by sorry
