-- Prove2me | Theorems.hex_0e.hex_0b.Thm_Nikodym_LowerBound_exists_notMem_of_ne_zero
-- name    : Nikodym.LowerBound.exists_notMem_of_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:56:59.899941+00:00
-- url     : https://prove2.me/theorems/0e0bdb6b-9a9d-54ad-8619-40a2801a0b5a
-- title:
--   Lower Bound: exists not Mem of ne zero
-- statement:
--   Blueprint F02: a nonzero element of `V_I(t)` has a representative in `P_{d,≤t} \ I`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L79-L84
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Defs.lean#L79-L84

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {t : ℕ}

theorem Nikodym.LowerBound.exists_notMem_of_ne_zero {v : MvPolynomial (Fin d) K ⧸ I}
    (hv : v ∈ restrictionSpace I t) (hv0 : v ≠ 0) :
    ∃ f ∈ restrictTotalDegree (Fin d) K t, f ∉ I ∧ Ideal.Quotient.mk I f = v := by sorry
