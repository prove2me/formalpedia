-- Prove2me | solution 1 for UpperTheory.V.Hi.JEx.eq_on_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:53:33.198557+00:00
-- url     : https://prove2.me/submissions/8d550bca-6ff6-404e-a5a4-41842302cb0e

import Definitions.hex_d1.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_Distinct
import Definitions.hex_43.hex_ac.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ContinuousResP
import Definitions.hex_8c.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_WeilGroupDenseInGaloisGroup
import Definitions.hex_3b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRootOfUnityFixedDvdWeilGroupDegreeStatement
import Definitions.hex_5f.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckePolynomialTorsion_EqOnTors
import Theorems.hex_af.hex_5c.Thm_UpperTheory_V_Hi_JEx_char_tors
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.SmGL UpperTheory.V UpperTheory.V.Hi
open UpperTheory.V.W (Plc)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.JEx
variable {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
  {A : ValuationSubring Ω} {w : Plc F} (h : IsPlaceOver A w)
include h
namespace UpperTheory.V.Hi.JEx
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Finite (IsLocalRing.ResidueField R)] (ψ ψ' : Dec (F := F) A →* Rˣ)
    (hψ : Alg.AdicCont (IsLocalRing.maximalIdeal R) fun g => (ψ g : R))
    (hψ' : Alg.AdicCont (IsLocalRing.maximalIdeal R) fun g => (ψ' g : R))
    (hI : ∀ g : Dec (F := F) A, (g : G F Ω) ∈ Ine (F := F) A → ψ g = ψ' g) (g : Dec (F := F) A) (M : ℕ) (hM : 0 < M)
    (hg : g ^ M ∈ (commutator (Dec (F := F) A)).topologicalClosure) : ψ g = ψ' g := by
  have hfg : (IsLocalRing.maximalIdeal R).FG := IsNoetherian.noetherian _
  haveI : Finite (R ⧸ IsLocalRing.maximalIdeal R) := ‹Finite (IsLocalRing.ResidueField R)›
  have hN : ∀ N : ℕ, Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ N) (ψ g : R) =
      Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ N) (ψ' g : R) := by
    intro N
    haveI : Finite (R ⧸ IsLocalRing.maximalIdeal R ^ N) := Ideal.finite_quotient_pow hfg N
    let mkN : R →* R ⧸ IsLocalRing.maximalIdeal R ^ N :=
      (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ N)).toMonoidHom
    let u : Dec (F := F) A →* (R ⧸ IsLocalRing.maximalIdeal R ^ N)ˣ := (Units.map mkN).comp ψ
    let u' : Dec (F := F) A →* (R ⧸ IsLocalRing.maximalIdeal R ^ N)ˣ := (Units.map mkN).comp ψ'
    have hu : IsLocallyConstant u :=
      IsLocallyConstant.desc _ Units.val (hψ N) (fun _ _ e => Units.ext e)
    have hu' : IsLocallyConstant u' :=
      IsLocallyConstant.desc _ Units.val (hψ' N) (fun _ _ e => Units.ext e)
    have hχN : IsLocallyConstant (u * u'⁻¹) := hu.mul hu'.inv
    have hres := char_tors h (u * u'⁻¹) hχN (by
      intro x hx
      show u x * (u' x)⁻¹ = 1
      have e : u x = u' x := by
        show Units.map mkN (ψ x) = Units.map mkN (ψ' x)
        rw [hI x hx]
      rw [e, mul_inv_cancel]) g M hM hg
    have e2 : u g = u' g := by
      have : u g * (u' g)⁻¹ = 1 := hres
      exact mul_inv_eq_one.mp this
    exact congrArg Units.val e2
  apply Units.ext
  rw [IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal R)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  exact Ideal.Quotient.eq.mp (hN n)
end UpperTheory.V.Hi.JEx
