-- Prove2me | Theorems.hex_12.hex_15.Thm_Nikodym_LowerBound_faithfulSMul_of_halg
-- name    : Nikodym.LowerBound.faithfulSMul_of_halg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:34.867925+00:00
-- url     : https://prove2.me/theorems/1215bef5-21e3-5da9-ba7a-654678cc1e52
-- title:
--   Lower Bound: faithful SMul of halg
-- statement:
--   Blueprint A06′: in the shared setting, `S` acts faithfully on `R`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L242-L249
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L242-L249

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.faithfulSMul_of_halg
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J)) :
    FaithfulSMul (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) := by sorry
