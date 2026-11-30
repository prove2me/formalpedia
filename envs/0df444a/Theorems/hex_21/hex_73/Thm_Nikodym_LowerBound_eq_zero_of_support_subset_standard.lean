-- Prove2me | Theorems.hex_21.hex_73.Thm_Nikodym_LowerBound_eq_zero_of_support_subset_standard
-- name    : Nikodym.LowerBound.eq_zero_of_support_subset_standard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:17:58.034355+00:00
-- url     : https://prove2.me/theorems/21738dbe-02f3-4fec-9e7c-5259560a2d26
-- title:
--   Lower Bound: eq zero of support subset standard
-- statement:
--   Blueprint H01: a polynomial supported on the standard exponents lies in `I` only if it is
--   zero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L200-L203
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/StandardMonomials.lean#L200-L203

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}

theorem Nikodym.LowerBound.eq_zero_of_support_subset_standard {f : MvPolynomial (Fin d) K}
    (hsupp : ↑f.support ⊆ standardExponents I) (hf : f ∈ I) : f = 0 := by sorry
