-- Prove2me | Theorems.hex_3e.hex_51.Thm_Nikodym_LowerBound_sup_span_range_ne_top
-- name    : Nikodym.LowerBound.sup_span_range_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:15:09.1051+00:00
-- url     : https://prove2.me/theorems/3e51340b-377d-5983-be87-2cd2cf4f8085
-- title:
--   Lower Bound: sup span range ne top
-- statement:
--   Blueprint A02: for a proper homogeneous `J` and linear forms `y`, `J ⊔ (y) ≠ ⊤`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L196-L200
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L196-L200

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}

theorem Nikodym.LowerBound.sup_span_range_ne_top {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1) :
    J ⊔ Ideal.span (Set.range y) ≠ ⊤ := by sorry
