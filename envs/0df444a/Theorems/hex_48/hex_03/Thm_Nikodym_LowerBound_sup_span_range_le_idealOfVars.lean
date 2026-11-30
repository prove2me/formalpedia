-- Prove2me | Theorems.hex_48.hex_03.Thm_Nikodym_LowerBound_sup_span_range_le_idealOfVars
-- name    : Nikodym.LowerBound.sup_span_range_le_idealOfVars
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:01:10.590602+00:00
-- url     : https://prove2.me/theorems/4803dcd7-cb5d-44a1-8ae8-93430761b18e
-- title:
--   Lower Bound: sup span range le ideal Of Vars
-- statement:
--   Blueprint A02: for a proper homogeneous `J` and linear forms `y`, `J ⊔ (y) ≤ 𝔪ₙ`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L187-L193
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L187-L193

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.sup_span_range_le_idealOfVars {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) :
    J ⊔ Ideal.span (Set.range y) ≤ idealOfVars (Fin n) K := by sorry
