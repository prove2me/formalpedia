-- Prove2me | Theorems.hex_2a.hex_4c.Thm_Nikodym_LowerBound_EventuallyPoly_sum
-- name    : Nikodym.LowerBound.EventuallyPoly.sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:17.334906+00:00
-- url     : https://prove2.me/theorems/2a4c3698-a604-5226-acd6-6acb04ad9282
-- title:
--   Eventually Poly: sum
-- statement:
--   Blueprint A03: eventually polynomial functions are closed under finite sums.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L71-L78
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L71-L78

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly

theorem Nikodym.LowerBound.EventuallyPoly.sum {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℚ} (hf : ∀ i ∈ s, EventuallyPoly (f i)) :
    EventuallyPoly (fun t ↦ ∑ i ∈ s, f i t) := by sorry
