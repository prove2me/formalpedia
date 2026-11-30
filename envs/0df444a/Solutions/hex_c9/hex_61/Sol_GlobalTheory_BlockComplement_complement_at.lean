-- Prove2me | solution 1 for GlobalTheory.BlockComplement.complement_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:31:49.831546+00:00
-- url     : https://prove2.me/submissions/db4cc338-e7d8-48d9-bc28-5169f547552a

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_7c.hex_ad.Thm_GlobalTheory_BlockComplement_exists_complement
import Theorems.hex_58.hex_69.Thm_GlobalTheory_BlockComplement_AE_eq_of_continuous
import Theorems.hex_97.hex_05.Thm_GlobalTheory_BlockComplement_eventually_out
import Theorems.hex_01.hex_b2.Thm_GlobalTheory_BlockComplement_normV_ne_zero
import Theorems.hex_50.hex_fa.Thm_GlobalTheory_BlockComplement_map_trace_eq_sum
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_fa.hex_f5.Thm_GlobalTheory_BlockComplement_HasTrace_list_sum
import Theorems.hex_47.hex_37.Thm_GlobalTheory_BlockComplement_ae_epsBar
import Theorems.hex_c9.hex_69.Thm_GlobalTheory_BlockComplement_continuous_chiBar
import Theorems.hex_9a.hex_31.Thm_GlobalTheory_BlockComplement_chiBar_succ
import Theorems.hex_be.hex_fd.Thm_GlobalTheory_BlockComplement_ae_chiBar
import Theorems.hex_34.hex_a6.Thm_GlobalTheory_BlockComplement_isoLoc_sum
import Theorems.hex_73.hex_68.Thm_GlobalTheory_BlockComplement_inf_part
import Theorems.hex_91.hex_f8.Thm_GlobalTheory_BlockComplement_hasTrace_part
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e5.hex_50.Thm_GlobalTheory_CoeffEmbedding_continuous_iotaOQ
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
variable (D : D7)
variable {D}
namespace GlobalTheory.BlockComplement
theorem _root_.solution (hC : GlobalTheory.TwSys.Cheb) (D : D7) (hG : GaloisRepsCusp D) : Complement_at D := by
  rintro i π hπ r₀ ⟨hr1, hr2, hr3⟩
  obtain ⟨P, hP, Pa, ⟨hB1, -, -, hB4, -, hB6⟩, hmem⟩ := (D.Z_tie i π).1 hπ
  have hinf : ∀ p ∈ Pa, ∀ τ, (D.naut.infG p.π τ).Nodup ∧
      ∀ z ∈ D.naut.infG p.π τ, ∃ k : ℤ, z = (k : ℂ) + ((D.R.nV : ℂ) - p.d) / 2 := fun p hp τ =>
    inf_part hp (hB1 p hp).2.1 τ _ (by rw [hB6, D.nbc.embAV_inf i P]; exact D.nbc.infW_alg _ _ τ)
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  obtain ⟨T, hT1, hT2, hT3⟩ := HasTrace.list_sum (l₁ ++ l₂) _ fun p hp => by
    have hp' : p ∈ l₁ ++ (⟨1, muEta D.naut i, D.R.t⟩ : Part D.naut.CG) :: l₂ := by
      simp only [List.mem_append, List.mem_cons] at hp ⊢
      tauto
    exact hasTrace_part hG i (hB1 _ hmem).2.2 (fun τ => (hinf _ hmem τ).2) p (hB1 p hp').1 (hB1 p hp').2.2
      (hinf p hp')
  have key : (fun g => iotaOQ D.nd D.naut i ((r₀ g : GL _ _) : Matrix (Fin D.R.nV) (Fin D.R.nV) _).trace) =
      fun g => T g + ∑ c : Fin D.R.t, chiBar D.naut i (c.1 + 1) g := by
    refine AE.eq_of_continuous hC ((GlobalTheory.CoeffEmbedding.continuous_iotaOQ _ _ _ D.nd D.naut i).comp hr1.matrix_trace)
      (hT2.add (continuous_finsetSum _ fun c _ => continuous_chiBar _)) ?_
    filter_upwards [hT3, ae_chiBar D.naut i, ae_epsBar D.naut i, eventually_out i,
      isoLoc_sum (A := D.naut) (l₁ ++ (⟨1, muEta D.naut i, D.R.t⟩ : Part D.naut.CG) :: l₂)]
      with w h1 h2 h3 h4 h5 hw B σ hB hσ
    apply (D.naut.iotaQC i).injective
    have hq := normV_ne_zero w
    have h6 := D.naut.pt_loc i P π hP w (h4 hw)
    rw [← hr3 w (h4 hw) B σ hB hσ, ← hB4 w hw] at h6
    refine (map_trace_eq_sum _ _ _ h6).trans ?_
    rw [D.naut.frobEig_tw _ _ h5.1, Multiset.sum_map_mul_right, Multiset.map_id', h5.2, map_add,
      h1 hw B σ hB hσ, map_sum, List.sum_map_mul_right]
    have h7 : ∑ c : Fin D.R.t, D.naut.iotaQC i (chiBar D.naut i (c.1 + 1) σ) =
        sumPart D.naut ⟨1, muEta D.naut i, D.R.t⟩ w *
          ((normV w : ℕ) : ℂ) ^ ((((1 - (D.R.nV : ℝ)) / 2 : ℝ)) : ℂ) := by
      rw [sumPart, ← List.sum_map_mul_right, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
        Finset.sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [chiBar_succ c.1 c.2, map_mul, map_zpow₀, h2 hw B σ hB hσ, h3 hw B σ hB hσ, ← Complex.cpow_intCast,
        mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hq, ← Complex.cpow_add _ _ hq]
      congr 2
      push_cast
      ring
    rw [h7]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    ring
  obtain ⟨ρ, h1, h2, h3⟩ := exists_complement (a := D.R.r) (t := D.R.t) (D.naut.iotaQ i) rfl r₀ (D.nd.chi i)
    hr1 hr2 hT1 fun g => congrFun key g
  exact ⟨ρ, h1, h2, h3⟩
end GlobalTheory.BlockComplement
