-- Prove2me | solution 1 for GlobalTheory.CMVal.ApproxHatO.exists_sub_mul_mem_hatO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:51:27.955073+00:00
-- url     : https://prove2.me/submissions/0892f54c-8345-4301-ba18-509d641e9cbc

import Mathlib
import Definitions.hex_d5.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EntireEqOfHalfPlane
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_35.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNeZeroAdeleCharEqCompMulTotallyReal
import Definitions.hex_11.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleApproximationModConductor
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_bc.hex_a9.Thm_GlobalTheory_AdeleCharTwist_denseRange_fin
import Theorems.hex_ad.hex_48.Thm_GlobalTheory_CMVal_PicFin_mul_mem_hatO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.ApproxHatO
namespace GlobalTheory.CMVal.ApproxHatO
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (c : Ideal (OF E)), c ≠ ⊥ →
    ∀ (y : (Af E)ˣ) (z : Af E), ∃ x : E, (z - algebraMap E (Af E) x) * ((y⁻¹ : (Af E)ˣ) : Af E) ∈ hatO c := by
  intro E _ _ _ c hc y z
  set N : ℕ := Ideal.absNorm c with hNdef
  have hN : N ≠ 0 := by rwa [hNdef, Ne, Ideal.absNorm_eq_zero_iff]
  have hNc : (N : OF E) ∈ c := Ideal.absNorm_mem c
  have hNE : (N : E) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set u : Af E := algebraMap E (Af E) (N : E)⁻¹ with hu
  set U : Set (Af E) := {a | ∀ v, (u * a * ((y⁻¹ : (Af E)ˣ) : Af E)) v ∈ v.adicCompletionIntegers E} with hU
  have hO : IsOpen {a : Af E | ∀ v, a v ∈ v.adicCompletionIntegers E} :=
    RestrictedProduct.isOpen_forall_mem
      (A := fun v : HeightOneSpectrum (𝓞 E) => (v.adicCompletionIntegers E : Set (v.adicCompletion E)))
      fun _ => Valued.isOpen_valuationSubring _
  have hV : IsOpen {x' : Af E | z - x' ∈ U} :=
    hO.preimage (((continuous_const.mul (continuous_const.sub continuous_id)).mul continuous_const))
  have hz : z ∈ {x' : Af E | z - x' ∈ U} := by
    show ∀ v, (u * (z - z) * ((y⁻¹ : (Af E)ˣ) : Af E)) v ∈ v.adicCompletionIntegers E
    intro v
    rw [sub_self, mul_zero, zero_mul]
    exact zero_mem _
  obtain ⟨x, hx⟩ := GlobalTheory.AdeleCharTwist.denseRange_fin.exists_mem_open hV ⟨z, hz⟩
  refine ⟨x, ?_⟩
  have key := GlobalTheory.CMVal.PicFin.mul_mem_hatO hNc (y := u * (z - algebraMap E (Af E) x) * ((y⁻¹ : (Af E)ˣ) : Af E)) hx
  have e : algebraMap E (Af E) (algebraMap (OF E) E (N : OF E)) * u = 1 := by
    rw [map_natCast, hu, ← map_mul, mul_inv_cancel₀ hNE, map_one]
  rwa [← mul_assoc, ← mul_assoc, e, one_mul] at key
end GlobalTheory.CMVal.ApproxHatO
