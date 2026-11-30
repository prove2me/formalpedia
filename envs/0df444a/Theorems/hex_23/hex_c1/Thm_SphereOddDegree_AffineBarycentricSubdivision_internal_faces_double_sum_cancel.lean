-- Prove2me | Theorems.hex_23.hex_c1.Thm_SphereOddDegree_AffineBarycentricSubdivision_internal_faces_double_sum_cancel
-- name    : SphereOddDegree.AffineBarycentricSubdivision.internal_faces_double_sum_cancel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:01:09.663576+00:00
-- url     : https://prove2.me/theorems/23c1b8d0-22da-4941-adc1-b62656fe93ef
-- title:
--   Affine Barycentric Subdivision: internal faces double sum cancel
-- statement:
--   Double internal-face cancellation after summing over all internal face indices.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L74-L87
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricFiniteCancellation.lean#L74-L87

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
set_option autoImplicit true
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.internal_faces_double_sum_cancel
    {ιx α M : Type} [Fintype ιx] [Fintype α] [DecidableEq α] [AddCommGroup M]
    (swapFor : ιx → α → α)
    (hswap_invol : ∀ i, Function.Involutive (swapFor i))
    (hswap_ne : ∀ i a, swapFor i a ≠ a)
    (T : α → ιx → M)
    (hpair : ∀ i a, T (swapFor i a) i = - T a i) :
    (∑ a : α, ∑ i : ιx, T a i) = 0 := by sorry
