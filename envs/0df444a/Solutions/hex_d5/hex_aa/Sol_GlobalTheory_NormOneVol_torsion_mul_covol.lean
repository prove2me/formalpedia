-- Prove2me | solution 1 for GlobalTheory.NormOneVol.torsion_mul_covol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:24:11.782426+00:00
-- url     : https://prove2.me/submissions/bc9cb37a-8dd9-4237-acba-24e8bbf3fa98

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_68.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeOneEqResidue
import Theorems.hex_92.hex_fb.Thm_GlobalTheory_NormOneVol_exists_domain
import Theorems.hex_ca.hex_c2.Thm_GlobalTheory_NormOneVol_lintegral_cone_slab
import Theorems.hex_8f.hex_12.Thm_GlobalTheory_NormOneVol_mem_autGL_iff
import Theorems.hex_75.hex_d1.Thm_GlobalTheory_NormOneVol_toMixed_act
import Theorems.hex_b7.hex_f6.Thm_GlobalTheory_NormOneVol_norm_toMixed
import Theorems.hex_71.hex_ff.Thm_GlobalTheory_NormOneVol_measurePreserving_toMixed
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_NormOneVol_measurable_act
import Theorems.hex_bd.hex_19.Thm_GlobalTheory_NormOneVol_measurePreserving_act
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.NormOneVol
variable (E : Type) [Field E] [NumberField E]
open NumberField.mixedEmbedding NumberField.InfinitePlace
variable {E}
open scoped Classical
namespace GlobalTheory.NormOneVol
theorem _root_.solution (hE : IsTotallyComplex E) (Λ : Submodule (𝓞 E) (Fin 1 → E))
    (h : Submodule.IsLattice E Λ) :
    (Units.torsionOrder E : ENNReal) *
      covol (autGL E 1 Λ) (haarGL E 1) {x | 1 ≤ detNorm E 1 x ∧ detNorm E 1 x < Real.exp 1} =
      volume (fundamentalCone.normLeOne E) := by
  have hN : Measurable (fun x : mixedSpace E => mixedEmbedding.norm x) :=
    (mixedEmbedding.continuous_norm E).measurable
  have hφ := measurePreserving_toMixed hE
  have hdet : Measurable (fun x : InfinitePlace E → Fin 1 → Fin 1 → ℂ => detNorm E 1 x) := by
    simp only [← norm_toMixed hE]; exact hN.comp hφ.measurable
  have hdact : ∀ u x, detNorm E 1 (act E u x) = detNorm E 1 x := fun u x => by
    rw [← norm_toMixed hE, ← norm_toMixed hE, toMixed_act hE, norm_unit_smul]
  let μ : Measure (InfinitePlace E → Fin 1 → Fin 1 → ℂ) :=
    volume.withDensity fun x => ENNReal.ofReal ((detNorm E 1 x)⁻¹ ^ 1)
  let A : Set (InfinitePlace E → Fin 1 → Fin 1 → ℂ) := {x | 1 ≤ detNorm E 1 x ∧ detNorm E 1 x < Real.exp 1}
  have hA : MeasurableSet A := hdet (measurableSet_Ico (a := 1) (b := Real.exp 1))
  have hC : MeasurableSet (toMixed E ⁻¹' fundamentalCone E) := hφ.measurable (measurableSet_fundamentalCone E)
  have : StandardBorelSpace (Fin 1 → ℂ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (Fin 1 → Fin 1 → ℂ) := StandardBorelSpace.pi_countable
  have : StandardBorelSpace (InfinitePlace E → Fin 1 → Fin 1 → ℂ) := StandardBorelSpace.pi_countable
  have : Countable (𝓞 E) := Countable.of_equiv _ (RingOfIntegers.basis E).equivFun.symm.toEquiv
  have : Countable (𝓞 E)ˣ := Units.val_injective.countable
  obtain ⟨F, hF, hcov, hvol, hmin⟩ := exists_domain μ (act E) (fun x => by ext; simp [act])
    (fun g h x => by ext; simp [act, mul_assoc]) measurable_act
    (fun g s hs => by
      rw [withDensity_apply _ hs, withDensity_apply _ (measurable_act g hs),
        ← (measurePreserving_act hE g).setLIntegral_comp_preimage hs (by fun_prop)]
      simp only [hdact])
    (Units.torsion E) (toMixed E ⁻¹' fundamentalCone E) A hC hA
    (fun g x hx => by simpa only [A, Set.mem_setOf_eq, hdact] using hx)
    (fun x hx => by
      obtain ⟨u, hu⟩ := fundamentalCone.exists_unit_smul_mem (x := toMixed E x)
        (by rw [norm_toMixed hE]; exact (lt_of_lt_of_le one_pos hx.1).ne')
      exact ⟨u, by rwa [Set.mem_preimage, toMixed_act hE]⟩)
    (fun x hx g => by
      rw [Set.mem_preimage, toMixed_act hE]
      exact fundamentalCone.unit_smul_mem_iff_mem_torsion hx g)
    (fun x hx g hg => by
      obtain ⟨w⟩ : Nonempty (InfinitePlace E) := inferInstance
      have h0 := fundamentalCone.normAtPlace_pos_of_mem hx w
      rw [normAtPlace_apply_of_isComplex (hE.isComplex w), norm_pos_iff] at h0
      have h1 : w.embedding ((g : 𝓞 E) : E) * x w 0 0 = x w 0 0 := congrFun (congrFun (congrFun hg w) 0) 0
      have h2 : w.embedding ((g : 𝓞 E) : E) = 1 := (mul_eq_right₀ h0).1 h1
      rw [map_eq_one_iff _ w.embedding.injective] at h2
      ext
      simpa using h2)
  have hiff : ∀ (D : Set (MatInf E 1)) (x : MatInf E 1),
      (∃ γ ∈ autGL E 1 Λ, γ * x ∈ D) ↔ ∃ u, act E u x ∈ D := by
    intro D x
    have hm : ∀ (u : (𝓞 E)ˣ) (γ : MatInf E 1), (∀ w a b, γ w a b = w.embedding ((u : 𝓞 E) : E)) →
        γ * x = act E u x := by
      intro u γ hγ
      funext w a b
      show (Matrix.of (γ w) * Matrix.of (x w)) a b = w.embedding ((u : 𝓞 E) : E) * x w a b
      rw [Subsingleton.elim a 0]
      simp [Matrix.mul_apply, hγ]
    constructor
    · rintro ⟨γ, hγ, hx⟩
      obtain ⟨u, hu⟩ := (mem_autGL_iff Λ h γ).1 hγ
      exact ⟨u, by rwa [← hm u γ hu]⟩
    · rintro ⟨u, hu⟩
      refine ⟨fun w _ _ => w.embedding ((u : 𝓞 E) : E), (mem_autGL_iff Λ h _).2 ⟨u, fun _ _ _ => rfl⟩, ?_⟩
      rwa [hm u _ fun _ _ _ => rfl]
  have hc : covol (autGL E 1 Λ) (haarGL E 1) {x | 1 ≤ detNorm E 1 x ∧ detNorm E 1 x < Real.exp 1} = μ F := by
    apply le_antisymm
    · exact iInf_le_of_le F (iInf_le_of_le hF (iInf_le_of_le (fun x hx => (hiff F x).2 (hcov x hx)) le_rfl))
    · exact le_iInf fun D => le_iInf fun hD => le_iInf fun hDc => hmin D hD fun x hx => (hiff D x).1 (hDc x hx)
  rw [hc, Units.torsionOrder, hvol, ← lintegral_cone_slab, withDensity_apply _ (hC.inter hA),
    ← hφ.setLIntegral_comp_preimage
      (s := fundamentalCone E ∩ {x | 1 ≤ mixedEmbedding.norm x ∧ mixedEmbedding.norm x < Real.exp 1}) ((measurableSet_fundamentalCone E).inter
      (hN (measurableSet_Ico (a := 1) (b := Real.exp 1)))) (by fun_prop)]
  simp only [A, pow_one, ← norm_toMixed hE]
  rfl
end GlobalTheory.NormOneVol
