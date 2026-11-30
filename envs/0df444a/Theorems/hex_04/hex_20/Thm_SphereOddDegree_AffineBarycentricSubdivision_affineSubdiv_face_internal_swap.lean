-- Prove2me | Theorems.hex_04.hex_20.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdiv_face_internal_swap
-- name    : SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_internal_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:00:24.547138+00:00
-- url     : https://prove2.me/theorems/0420955c-1c61-4c37-b3e7-b9286a7bfbfa
-- title:
--   Affine Barycentric Subdivision: affine Subdiv face internal swap
-- statement:
--   Internal adjacent-swap affine face identity.
--
--   Let `τ` be the adjacent transposition swapping the `i`-th and `(i+1)`-st
--   positions in `Fin (n+2)`. The two affine subdivision maps associated to `π`
--   and `τ.trans π` agree on the hyperface where the deleted internal coordinate
--   `Fin.castSucc i` is zero.
--
--   In particular, after precomposition with the ordinary coface map
--   `δ_i : Δ^n → Δ^(n+1)` whose image is this hyperface, this gives the usual
--   identity
--
--   `a_π ∘ δ_i = a_(τ.trans π) ∘ δ_i`.
--
--   The coface map itself is intentionally not mentioned in the statement, so the
--   lemma is independent of the library's exact face-map API.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapFace.lean#L63-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AffineInternalSwapFace.lean#L63-L72

import Definitions.hex_a7.hex_ef.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapLemmas
import Definitions.hex_76.hex_92.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineInternalSwapFace
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.affineSubdiv_face_internal_swap {n : ℕ}
    (π : Equiv.Perm (Fin (n + 2))) (i : Fin (n + 1)) (x : Delta (n + 1))
    (hx : x (Fin.castSucc i) = 0) :
    affineSubdivMap (n + 1) π x =
      affineSubdivMap (n + 1)
        ((Equiv.swap (Fin.castSucc i) (Fin.succ i)).trans π) x := by sorry
