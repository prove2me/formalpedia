-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.CoverPl.exists_frac_compl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:46:37.043611+00:00
-- url     : https://prove2.me/submissions/5b8b5d5b-69c7-42e6-9cef-ed2d9f49fead

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_7d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistIndexOfCoefficientFieldPlace
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX
  GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep GlobalTheory.HeightCounting.FormsStep.CoverPl
variable {K : Type} [Field K]
namespace GlobalTheory.HeightCounting.FormsStep.CoverPl
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] [IsDedekindDomain A] [Algebra A K] [IsFractionRing A K]
    (q : Ideal A) [q.IsPrime] (hq : q ≠ ⊥) (z : K) :
    ∃ a s : A, s ∉ q ∧ (z * algebraMap A K s = algebraMap A K a ∨ z * algebraMap A K a = algebraMap A K s) := by
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective A z
  haveI := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hq (Localization.AtPrime q)
  have hinj : Function.Injective (algebraMap A (Localization.AtPrime q)) :=
    IsLocalization.injective _ q.primeCompl_le_nonZeroDivisors
  have hy0 : algebraMap A K y ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
  obtain ⟨c, hc⟩ := ValuationRing.cond (algebraMap A (Localization.AtPrime q) x)
    (algebraMap A (Localization.AtPrime q) y)
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl c
  have hs := IsLocalization.mk'_spec (Localization.AtPrime q) a s
  rcases hc with hc | hc
  · have h : x * a = y * s := hinj (by
      rw [map_mul, map_mul, ← hs, ← hc]
      ring)
    refine ⟨a, s, s.2, Or.inr ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hy0, ← map_mul, ← map_mul, h, mul_comm]
  · have h : y * a = x * s := hinj (by
      rw [map_mul, map_mul, ← hs, ← hc]
      ring)
    refine ⟨a, s, s.2, Or.inl ?_⟩
    rw [div_mul_eq_mul_div, div_eq_iff hy0, ← map_mul, ← map_mul, ← h, mul_comm]
end GlobalTheory.HeightCounting.FormsStep.CoverPl
