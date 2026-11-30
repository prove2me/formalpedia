-- Prove2me | Theorems.hex_38.hex_c5.Thm_Nikodym_LowerBound_algebraMap_eq_mk_aeval
-- name    : Nikodym.LowerBound.algebraMap_eq_mk_aeval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:33:39.853752+00:00
-- url     : https://prove2.me/theorems/38c531fb-426f-5fa0-a593-50c84859a2fd
-- title:
--   Lower Bound: algebra Map eq mk aeval
-- statement:
--   Blueprint A06′: in the shared setting, `algebraMap S R p` is the class of `aeval y p`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L265-L273
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L265-L273

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.algebraMap_eq_mk_aeval
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (p : MvPolynomial (Fin s) K) :
    algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) p =
      Ideal.Quotient.mk J (MvPolynomial.aeval y p) := by sorry
