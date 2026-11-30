-- Prove2me | solution 1 for GlobalTheory.SUtoU.classF_of_classS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:32.374771+00:00
-- url     : https://prove2.me/submissions/397240b7-3f71-4173-b7fb-dadac04ea1e8

import Mathlib
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_f7.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmulOneMem
import Definitions.hex_2a.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraParameterDescentStatement
import Definitions.hex_4e.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtensionPreservesPropertiesStatement
import Definitions.hex_52.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestTypeParameterAscentStatement
import Definitions.hex_b8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryToSpecialUnitaryLocalStatement
import Definitions.hex_1a.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SquareIntegrableIffExtensionStatement
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClassificationOfSpecialUnitary
import Theorems.hex_15.hex_36.Thm_GlobalTheory_SUtoU_equivOn_of_ext
import Theorems.hex_88.hex_47.Thm_GlobalTheory_SUtoU_parS_meanFree
import Theorems.hex_b1.hex_b2.Thm_GlobalTheory_SUtoU_famU_spec
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_ad.hex_e6.Thm_GlobalTheory_CentralChar_central_char
import Theorems.hex_7b.hex_79.Thm_GlobalTheory_T_extension_preserves_properties
import Theorems.hex_a0.hex_71.Thm_GlobalTheory_T_lowest_type_parameter_ascent
import Theorems.hex_21.hex_33.Thm_GlobalTheory_T_square_integrable_iff_extension
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_coe_circleToUnits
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GroundTheory.Global.coe_circleToUnits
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUtoU
variable {n : ℕ}
namespace GlobalTheory.SUtoU
theorem _root_.solution : ∀ (n : ℕ), 1 ≤ n → ∀ ε : Fin n → Bool, ClassS ε → ClassF ε := by
  intro n hn ε hS
  obtain ⟨F, hP, hE⟩ := hS
  refine ⟨famU ε F, fun lam hlam => ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, h⟩ := famU_spec hn ε F hP lam hlam
    exact h
  · rintro lam lam' hlam ⟨w, hw, rfl⟩
    have hlam' : IsParU (lam ∘ w) := ⟨hlam.1.comp w.injective, fun a => hlam.2 (w a)⟩
    obtain ⟨m, hs, he, -⟩ := famU_spec hn ε F hP lam hlam
    obtain ⟨m', hs', he', -⟩ := famU_spec hn ε F hP _ hlam'
    have hsum : ∑ a, lam (w a) = ∑ a, lam a := Equiv.sum_comp w lam
    have hmm : m' = m := by exact_mod_cast (hs'.symm.trans ((show ∑ a, (lam ∘ w) a = ∑ a, lam a from hsum).trans hs))
    subst hmm
    refine equivOn_of_ext hn ε _ he he' ?_
    have hc : ConjK ε (meanFree lam) (meanFree (lam ∘ w)) := ⟨w, hw, by funext a; simp [meanFree, Function.comp_apply, hsum]⟩
    exact (hP.2 _ _ (parS_meanFree hn hlam) (parS_meanFree hn hlam')).2 hc
  · intro H' _ _ σ hσ
    obtain ⟨hc, hnt, hu, hirr, hsq⟩ := hσ
    obtain ⟨m, hm⟩ := GlobalTheory.CentralChar.central_char n hn ε H' σ hc hnt hu hirr
    obtain ⟨huS, hirrS, -, -⟩ := GlobalTheory.T.extension_preserves_properties n hn ε H' m σ σ hm
    have hsqS := (GlobalTheory.T.square_integrable_iff_extension n hn ε H' m σ σ hm hu).1 hsq
    obtain ⟨lam', hpar', T, hT⟩ := hE H' σ ⟨hc, hnt, huS hu, hirrS.1 hirr, hsqS⟩
    let ρ : Matrix (Fin n) (Fin n) ℂ → (F.H lam' →L[ℂ] F.H lam') := fun g =>
      (T.toContinuousLinearEquiv : H' →L[ℂ] F.H lam').comp
        ((σ g).comp (T.symm.toContinuousLinearEquiv : F.H lam' →L[ℂ] H'))
    have hρ : Ext ε m (F.π lam') ρ := by
      intro z hz g hg
      ext v
      have h1 : ρ (z • g) v = T (σ (z • g) (T.symm v)) := rfl
      rw [h1, hm z hz g hg, _root_.smul_apply, _root_.smul_apply,
        LinearIsometryEquiv.map_smul, hT g hg, LinearIsometryEquiv.apply_symm_apply]
    obtain ⟨S, hS, -⟩ := (hP.1 lam' hpar').2.2.1
    obtain ⟨hparU, hsumU⟩ := GlobalTheory.T.lowest_type_parameter_ascent n hn ε (F.H lam') m (F.π lam') ρ hρ lam' hpar' ⟨S, hS⟩
    refine ⟨fun a => lam' a + (m : ℝ) / n, hparU, ?_⟩
    obtain ⟨m₁, hs₁, he₁, -⟩ := famU_spec hn ε F hP _ hparU
    have hm₁ : m₁ = m := by exact_mod_cast hs₁.symm.trans hsumU
    subst hm₁
    have hμ : meanFree (fun a => lam' a + (m₁ : ℝ) / n) = lam' := by
      funext a; simp only [meanFree]; rw [hsumU]; ring
    have key : ∀ ν, ν = lam' → EquivOn (SUset ε) σ (F.π ν) := by rintro ν rfl; exact ⟨T, hT⟩
    exact equivOn_of_ext hn ε _ hm he₁ (key _ hμ)
end GlobalTheory.SUtoU
