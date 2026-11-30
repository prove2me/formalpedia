-- Prove2me | Theorems.hex_1f.hex_a2.Thm_Nikodym_LowerBound_finite_of_pow_idealOfVars_le
-- name    : Nikodym.LowerBound.finite_of_pow_idealOfVars_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:50:05.933789+00:00
-- url     : https://prove2.me/theorems/1fa22f17-7aa7-53ef-b306-3401e94f067d
-- title:
--   Lower Bound: finite of pow ideal Of Vars le
-- statement:
--   Blueprint A02.h: **module-finiteness of `Q ⧸ J` over `MvPolynomial (Fin s) K`** for the algebra
--   structure `(MvPolynomial.aeval fun i ↦ mk J (y i)).toRingHom.toAlgebra`, from
--   `𝔪ₙ ^ N ≤ J ⊔ (y)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L456-L465
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/LinearNormalization.lean#L456-L465

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
set_option synthInstance.maxHeartbeats 80000

theorem Nikodym.LowerBound.finite_of_pow_idealOfVars_le {J : Ideal (MvPolynomial (Fin n) K)}
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) {s N : ℕ}
    {y : Fin s → MvPolynomial (Fin n) K} (hy : ∀ i, (y i).IsHomogeneous 1)
    (hN : idealOfVars (Fin n) K ^ N ≤ J ⊔ Ideal.span (Set.range y)) :
    letI : Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) :=
      (MvPolynomial.aeval (R := K) fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom.toAlgebra
    Module.Finite (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by sorry
