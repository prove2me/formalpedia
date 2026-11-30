-- Prove2me | Theorems.hex_34.hex_5e.Thm_Nikodym_LowerBound_le_idealOfVars_of_isHomogeneous
-- name    : Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:51:22.130589+00:00
-- url     : https://prove2.me/theorems/345ea8ea-e0d8-4e52-928a-778d436d4ab9
-- title:
--   Lower Bound: le ideal Of Vars of is Homogeneous
-- statement:
--   Blueprint A02.b: a proper homogeneous ideal is contained in the ideal `𝔪 = (X i)_i` of the
--   variables (its elements have zero constant term).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L259-L271
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedLemmas.lean#L259-L271

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}

theorem Nikodym.LowerBound.le_idealOfVars_of_isHomogeneous {J : Ideal (MvPolynomial σ K)}
    (hJ : J.IsHomogeneous (homogeneousSubmodule σ K)) (hJ' : J ≠ ⊤) : J ≤ idealOfVars σ K := by sorry
