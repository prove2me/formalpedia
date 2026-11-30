-- Prove2me | solution 1 for Nikodym.LowerBound.noZeroSMulDivisors_of_halg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:54.943508+00:00
-- url     : https://prove2.me/submissions/f4e1e43e-3c1f-4a03-a046-6333c76e62c6

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_15.hex_74.Thm_Nikodym_LowerBound_algebraMap_injective_of_halg

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution [J.IsPrime]
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    (hinj : Function.Injective (MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk J (y i)) :
      MvPolynomial (Fin s) K →ₐ[K] MvPolynomial (Fin n) K ⧸ J)) :
    NoZeroSMulDivisors (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) where
  eq_zero_or_eq_zero_of_smul_eq_zero {c x} h := by
    rw [Algebra.smul_def] at h
    refine (mul_eq_zero.mp h).imp (fun hc ↦ ?_) id
    exact (map_eq_zero_iff _ (algebraMap_injective_of_halg halg hinj)).mp hc
end Nikodym.LowerBound
