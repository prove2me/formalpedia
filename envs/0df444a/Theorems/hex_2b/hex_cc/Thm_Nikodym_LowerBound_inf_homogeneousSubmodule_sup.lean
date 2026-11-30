-- Prove2me | Theorems.hex_2b.hex_cc.Thm_Nikodym_LowerBound_inf_homogeneousSubmodule_sup
-- name    : Nikodym.LowerBound.inf_homogeneousSubmodule_sup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:35:30.641448+00:00
-- url     : https://prove2.me/theorems/2bcc4d3d-17f2-51df-a2c2-acb19a7dfa76
-- title:
--   Lower Bound: inf homogeneous Submodule sup
-- statement:
--   Blueprint B02(i): the degree-`t` piece of `A ⊔ B` is `A_t ⊔ B_t` for homogeneous `A, B`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L198-L214
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L198-L214

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}

theorem Nikodym.LowerBound.inf_homogeneousSubmodule_sup (hA : A.IsHomogeneous (homogeneousSubmodule σ K))
    (hB : B.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    (A ⊔ B).restrictScalars K ⊓ homogeneousSubmodule σ K t =
      (A.restrictScalars K ⊓ homogeneousSubmodule σ K t) ⊔
        (B.restrictScalars K ⊓ homogeneousSubmodule σ K t) := by sorry
