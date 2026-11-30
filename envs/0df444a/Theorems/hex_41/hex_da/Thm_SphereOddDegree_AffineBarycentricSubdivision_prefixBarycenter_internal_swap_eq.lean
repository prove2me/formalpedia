-- Prove2me | Theorems.hex_41.hex_da.Thm_SphereOddDegree_AffineBarycentricSubdivision_prefixBarycenter_internal_swap_eq
-- name    : SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_internal_swap_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:24:39.534682+00:00
-- url     : https://prove2.me/theorems/41dad853-a73e-427e-b8e9-5d4222bd8374
-- title:
--   Affine Barycentric Subdivision: prefix Barycenter internal swap eq
-- statement:
--   Prefix barycenters are unchanged by the internal adjacent swap, except at
--    the deleted prefix index itself.
--
--   This is the main local affine fact needed for the internal-face cancellation in
--    the proof that barycentric subdivision commutes with the singular boundary.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L114-L122
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapLemmas.lean#L114-L122

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.prefixBarycenter_internal_swap_eq {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1))
    (k : Fin (n + 2)) (hk : k ≠ Fin.castSucc i) :
    prefixBarycenter (n + 1) π k =
      prefixBarycenter (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) k := by sorry
