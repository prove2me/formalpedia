-- Prove2me | Theorems.hex_28.hex_9a.Thm_Nikodym_LowerBound_algebraMap_C_eq_mk
-- name    : Nikodym.LowerBound.algebraMap_C_eq_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:18:32.886067+00:00
-- url     : https://prove2.me/theorems/289af854-7358-5ce0-b61a-12f328311476
-- title:
--   Lower Bound: algebra Map C eq mk
-- statement:
--   Node A07′: in the shared setting, `algebraMap S R (C a) = mk J (C a)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L187-L193
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/GradedNorm.lean#L187-L193

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}

theorem Nikodym.LowerBound.algebraMap_C_eq_mk [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom) (a : K) :
    algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) (C a) =
      Ideal.Quotient.mk J (C a) := by sorry
