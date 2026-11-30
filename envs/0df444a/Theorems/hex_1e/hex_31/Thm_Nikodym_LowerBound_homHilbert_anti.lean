-- Prove2me | Theorems.hex_1e.hex_31.Thm_Nikodym_LowerBound_homHilbert_anti
-- name    : Nikodym.LowerBound.homHilbert_anti
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:37.69816+00:00
-- url     : https://prove2.me/theorems/1e317992-9447-4548-a922-ec0f3fef0940
-- title:
--   Lower Bound: hom Hilbert anti
-- statement:
--   Blueprint B01: `homHilbert` is antitone in the ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L130-L133
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L130-L133

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable [Finite σ]

theorem Nikodym.LowerBound.homHilbert_anti {A B : Ideal (MvPolynomial σ K)} (h : A ≤ B) (t : ℕ) :
    homHilbert B t ≤ homHilbert A t := by sorry
