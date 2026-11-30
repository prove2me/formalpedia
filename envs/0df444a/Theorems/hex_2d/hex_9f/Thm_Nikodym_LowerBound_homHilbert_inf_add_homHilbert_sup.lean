-- Prove2me | Theorems.hex_2d.hex_9f.Thm_Nikodym_LowerBound_homHilbert_inf_add_homHilbert_sup
-- name    : Nikodym.LowerBound.homHilbert_inf_add_homHilbert_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:32.392519+00:00
-- url     : https://prove2.me/theorems/2d9f469e-d7e8-5b07-85c8-05740195f1be
-- title:
--   Lower Bound: hom Hilbert inf add hom Hilbert sup
-- statement:
--   Blueprint B02(i): inclusion–exclusion for the homogeneous Hilbert function of homogeneous
--   ideals: `homHilbert (A ⊓ B) t + homHilbert (A ⊔ B) t = homHilbert A t + homHilbert B t`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L218-L235
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L218-L235

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}

theorem Nikodym.LowerBound.homHilbert_inf_add_homHilbert_sup [Finite σ]
    (hA : A.IsHomogeneous (homogeneousSubmodule σ K))
    (hB : B.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    homHilbert (A ⊓ B) t + homHilbert (A ⊔ B) t = homHilbert A t + homHilbert B t := by sorry
