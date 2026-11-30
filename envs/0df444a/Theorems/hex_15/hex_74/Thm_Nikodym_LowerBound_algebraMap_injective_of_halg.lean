-- Prove2me | Theorems.hex_15.hex_74.Thm_Nikodym_LowerBound_algebraMap_injective_of_halg
-- name    : Nikodym.LowerBound.algebraMap_injective_of_halg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:17:59.231439+00:00
-- url     : https://prove2.me/theorems/15742487-7dce-5061-ade2-9b106ca461bc
-- title:
--   Lower Bound: algebra Map injective of halg
-- statement:
--   Blueprint A06′: in the shared setting, `algebraMap S R` is injective.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L231-L239
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/FreeFiber.lean#L231-L239

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra

theorem Nikodym.LowerBound.algebraMap_injective_of_halg
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J)) :
    Function.Injective (algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)) := by sorry
