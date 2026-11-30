-- Prove2me | Theorems.hex_2f.hex_3f.Thm_Nikodym_LowerBound_slice_anti
-- name    : Nikodym.LowerBound.slice_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:43:13.623724+00:00
-- url     : https://prove2.me/theorems/2f3f0acd-5609-4730-995b-8eb563f1b5ef
-- title:
--   Lower Bound: slice anti
-- statement:
--   Blueprint A03: the slices of a divisor-closed set form an antitone chain.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L160-L167
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L160-L167

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}

theorem Nikodym.LowerBound.slice_anti {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) {j j' : ℕ} (h : j ≤ j') :
    slice S j' ⊆ slice S j := by sorry
