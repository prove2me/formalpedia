-- Prove2me | Theorems.hex_31.hex_bc.Thm_Nikodym_LowerBound_layerCard_eq_sum_slice
-- name    : Nikodym.LowerBound.layerCard_eq_sum_slice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:23:07.337186+00:00
-- url     : https://prove2.me/theorems/31bcf81d-0266-463d-b9ed-7c697d19b837
-- title:
--   Lower Bound: layer Card eq sum slice
-- statement:
--   Blueprint A03: the degree-`t` layer of `S ⊆ ℕ^{N+1}` decomposes along the last coordinate
--   `j ≤ t` into the degree-`(t - j)` layers of the slices.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L171-L204
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L171-L204

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}

theorem Nikodym.LowerBound.layerCard_eq_sum_slice (S : Set (Fin (N + 1) → ℕ)) (t : ℕ) :
    layerCard S t = ∑ j ∈ range (t + 1), layerCard (slice S j) (t - j) := by sorry
