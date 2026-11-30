-- Prove2me | solution 1 for GlobalTheory.LocDict.exists_inv_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:24:04.520418+00:00
-- url     : https://prove2.me/submissions/6469e1c6-3eb6-457d-bca1-3a4d5a9f703c

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_84.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapApply
import Theorems.hex_32.hex_dd.Thm_GlobalTheory_LocDict_exists_inv
import Theorems.hex_d5.hex_86.Thm_GlobalTheory_LocDict_eps_eq
import Theorems.hex_2c.hex_86.Thm_GlobalTheory_LocDict_one_tmul_mem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_80.hex_e5.Thm_Formalism_UG_P_csGlob_tmul_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.LocDict
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ι" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.LocDict
theorem _root_.solution (σ : E →ₐ[F] E) (hs : ∀ e, (σ : E →+* E) ((σ : E →+* E) e) = e)
    (hfix : ∀ e : E, σ e = e → ∃ a : F, algebraMap F E a = e)
    (v : HeightOneSpectrum (𝓞 F)) (p : Ideal (𝓞 E)) (hp : p.IsPrime)
    (hpv : p.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (s : 𝓞 E) (h1 : s ∉ p)
    (h2 : ∀ t : 𝓞 E, algebraMap (𝓞 E) E t = (σ : E →+* E) (algebraMap (𝓞 E) E s) → t ∉ p) :
    ∃ u ∈ 𝒮, u * ι (algebraMap (𝓞 E) E s) = afsplitEps E v := by
  set s' := algebraMap (𝓞 E) E s with hs'
  have hsint : IsIntegral ℤ s' := RingOfIntegers.isIntegral_coe s
  have hσint : IsIntegral ℤ ((σ : E →+* E) s') := hsint.map (σ : E →+* E).toIntAlgHom
  obtain ⟨sb, hsb⟩ : ∃ sb : 𝓞 E, algebraMap (𝓞 E) E sb = (σ : E →+* E) s' := ⟨⟨_, hσint⟩, rfl⟩
  have hsbp : sb ∉ p := h2 sb hsb
  have hfixN : σ ((σ : E →+* E) s' * s') = (σ : E →+* E) s' * s' := by
    show (σ : E →+* E) ((σ : E →+* E) s' * s') = (σ : E →+* E) s' * s'
    rw [map_mul, hs, mul_comm]
  obtain ⟨a, ha⟩ := hfix _ hfixN
  have haint : IsIntegral ℤ a := by
    rw [← isIntegral_algHom_iff (algebraMap F E).toIntAlgHom (algebraMap F E).injective]
    show IsIntegral ℤ (algebraMap F E a)
    rw [ha]
    exact hσint.mul hsint
  obtain ⟨aO, haO'⟩ : ∃ aO : 𝓞 F, algebraMap (𝓞 F) F aO = a := ⟨⟨a, haint⟩, rfl⟩
  have haO : algebraMap (𝓞 F) E aO = (σ : E →+* E) s' * s' := by
    rw [IsScalarTower.algebraMap_apply (𝓞 F) F E, haO', ha]
  have haOv : aO ∉ v.asIdeal := by
    rw [← hpv, Ideal.mem_comap]
    intro hmem
    have heq : algebraMap (𝓞 F) (𝓞 E) aO = sb * s := by
      apply IsFractionRing.injective (𝓞 E) E
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E, haO, map_mul, hsb]
    rw [heq] at hmem
    rcases hp.mem_or_mem hmem with h | h
    · exact hsbp h
    · exact h1 h
  obtain ⟨u0, hu0, hu0e⟩ := GlobalTheory.LocDict.exists_inv v aO haOv
  have key : (1 : E) ⊗ₜ[F] (u0 * algebraMap (𝓞 F) 𝔸 aO) =
      ((1 : E) ⊗ₜ[F] u0) * ι (algebraMap (𝓞 F) E aO) := by
    rw [← mul_one (algebraMap (𝓞 F) E aO), ← csGlob_tmul_int, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
  refine ⟨ι ((σ : E →+* E) s') * ((1 : E) ⊗ₜ[F] u0), mul_mem ?_ (GlobalTheory.LocDict.one_tmul_mem hu0), ?_⟩
  · rw [← hsb]
    exact adelstab_incl_int sb
  · rw [GlobalTheory.LocDict.eps_eq, ← hu0e, key, haO, map_mul]
    ring
end GlobalTheory.LocDict
