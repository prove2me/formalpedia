-- Prove2me | solution 1 for GlobalTheory.TwistDet.prime_normV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:51:39.981459+00:00
-- url     : https://prove2.me/submissions/54e4b7ff-7b18-4ab9-ad05-9fddcf62d9b2

import Mathlib
import Definitions.hex_15.hex_da.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ZmodTwoQuadraticNeZero
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.AntiRamConj
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7}
namespace GlobalTheory.TwistDet
theorem _root_.solution {v : PlE D.host} (h : v.asIdeal.inertiaDeg ℤ = 1) : (normV v).Prime := by
  have := v.isPrime
  have h1 := Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal
  rw [h, pow_one] at h1
  have h2 : Ideal.absNorm v.asIdeal = normV v := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (v.asIdeal.under ℤ)).principal
  have ha' : v.asIdeal.under ℤ = Ideal.span {a} := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [ha', Ideal.span_singleton_zero, Ideal.absNorm_bot] at h1
    exact v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h1.symm)
  have hpa : Prime a := (Ideal.span_singleton_prime ha0).1 (ha' ▸ inferInstance)
  rw [← h2, ← h1, ha', Ideal.absNorm_span_singleton, Algebra.norm_self]
  exact Int.prime_iff_natAbs_prime.1 hpa
end GlobalTheory.TwistDet
