-- Prove2me | Theorems.hex_29.hex_8a.Thm_Nikodym_LowerBound_EventuallyPoly_congr
-- name    : Nikodym.LowerBound.EventuallyPoly.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:34:23.317952+00:00
-- url     : https://prove2.me/theorems/298aab90-f319-493e-a2c9-2d52904254c1
-- title:
--   Eventually Poly: congr
-- statement:
--   Blueprint A03: a function eventually equal to an eventually polynomial function is eventually
--   polynomial.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L52-L55
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/HilbertPolynomial.lean#L52-L55

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly

theorem Nikodym.LowerBound.EventuallyPoly.congr {h h' : ℕ → ℚ} (hh : EventuallyPoly h) (heq : ∀ᶠ t : ℕ in atTop, h t = h' t) :
    EventuallyPoly h' := by sorry
