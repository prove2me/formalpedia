-- Prove2me | solution 1 for GlobalTheory.GO.EighthRoots.quarticFields_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:29:25.115952+00:00
-- url     : https://prove2.me/submissions/2a4efad9-4dff-4c9c-ac38-b6f6b3c969cc

import Mathlib
import Definitions.hex_1e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlTieOfCore
import Definitions.hex_b5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFieldsOkEleven
import Theorems.hex_59.hex_6b.Thm_GlobalTheory_GO_EighthRoots_conj_conj
import Theorems.hex_60.hex_ec.Thm_GlobalTheory_GO_EighthRoots_conj_ne_one
import Theorems.hex_ba.hex_8f.Thm_GlobalTheory_GO_EighthRoots_mem_Kq
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_bc.hex_2c.Thm_Formalism_HC_HostRaw_conj_ne_one
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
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
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
noncomputable section
open GlobalTheory GlobalTheory.GO GlobalTheory.GO.EighthRoots
variable (E : Type) [Field E] [NumberField E] [IsCMField E] (σ : E ≃ₐ[ℚ] E)
namespace GlobalTheory.GO.EighthRoots
theorem _root_.solution [IsGalois ℚ E] (hab : ∀ s t : E ≃ₐ[ℚ] E, s * t = t * s) (h4 : Module.finrank ℚ E = 4)
    (h1 : σ ≠ 1) (h2 : σ * σ = 1) (hc : σ ≠ conj E) : (quarticFields E σ).Ok := by
  classical
  have hr : Module.finrank (maximalRealSubfield E) E = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  have hcc : conj E * conj E = 1 := AlgEquiv.ext (conj_conj E)
  have hσc1 : σ * conj E ≠ 1 := fun h => hc (by rw [← mul_one σ, ← hcc, ← mul_assoc, h, one_mul])
  have hσc2 : σ * conj E ≠ σ := fun h => conj_ne_one E (by simpa using h)
  have hσc3 : σ * conj E ≠ conj E := fun h => h1 (by simpa using h)
  refine
    { realF := inferInstanceAs (IsTotallyReal (maximalRealSubfield E))
      rankE := hr
      star_F := fun x => IsCMField.complexConj_apply_eq_self E x
      conjE := fun φ x => IsCMField.complexEmbedding_complexConj E φ x
      cplxE := inferInstanceAs (IsTotallyComplex E)
      emb_star := fun b x => ?_
      card_Tau := ?_
      emb_inj := fun a b h => ?_
      emb_ne := fun a b h => ?_
      emb_all := fun φ => ?_
      cplxK := inferInstanceAs (IsTotallyComplex E)
      normalK := inferInstanceAs (Normal ℚ E)
      conjK := ⟨Classical.arbitrary (E →+* ℂ), fun x => IsCMField.complexEmbedding_complexConj E _ x⟩
      quad := ?_ }
  · cases b
    · rfl
    · exact AlgEquiv.congr_fun (hab σ (conj E)) x
  · have := Module.finrank_mul_finrank ℚ (maximalRealSubfield E) E
    rw [hr, h4] at this
    change Fintype.card Bool = Module.finrank ℚ (maximalRealSubfield E)
    rw [Fintype.card_bool]
    omega
  · cases a <;> cases b
    · rfl
    · exact absurd (AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm) h1
    · exact absurd (AlgEquiv.ext fun x => RingHom.congr_fun h x) h1
    · rfl
  · cases a <;> cases b
    · exact conj_ne_one E (AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm)
    · exact hσc1 (AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm)
    · exact hc (AlgEquiv.ext fun x => RingHom.congr_fun h x)
    · exact hσc2 (AlgEquiv.ext fun x => (RingHom.congr_fun h x).symm)
  · let g : E ≃ₐ[ℚ] E := AlgEquiv.ofBijective φ.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _)
    have hcard : Fintype.card (E ≃ₐ[ℚ] E) = 4 := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h4]
    have hu : ({1, σ, conj E, σ * conj E} : Finset (E ≃ₐ[ℚ] E)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hσc3.symm]
      · simp [hc, hσc2.symm]
      · simp [h1.symm, (conj_ne_one E).symm, hσc1.symm]
    have hg : g ∈ ({1, σ, conj E, σ * conj E} : Finset (E ≃ₐ[ℚ] E)) := hu ▸ Finset.mem_univ g
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with h | h | h | h
    · exact ⟨false, Or.inl (RingHom.ext fun x => AlgEquiv.congr_fun h x)⟩
    · exact ⟨true, Or.inl (RingHom.ext fun x => AlgEquiv.congr_fun h x)⟩
    · exact ⟨false, Or.inr (RingHom.ext fun x => AlgEquiv.congr_fun h x)⟩
    · exact ⟨true, Or.inr (RingHom.ext fun x => AlgEquiv.congr_fun h x)⟩
  · have ho : orderOf σ = 2 := orderOf_eq_prime (by rw [pow_two, h2]) h1
    have hM := IntermediateField.finrank_fixedField_eq_card (Subgroup.zpowers σ)
    rw [Nat.card_zpowers, ho] at hM
    have ht := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers σ)) E
    rw [hM, h4] at ht
    have he : (IntermediateField.fixedField (Subgroup.zpowers σ)).toSubfield = (quarticFields E σ).Kq := by
      ext x
      rw [mem_Kq, IntermediateField.mem_toSubfield, IntermediateField.mem_fixedField_iff]
      constructor
      · exact fun h => h σ (Subgroup.mem_zpowers σ)
      · intro h f hf
        exact (Subgroup.zpowers_le (H := MulAction.stabilizer (E ≃ₐ[ℚ] E) x)).2 h hf
    have h3 : Module.finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers σ)).toSubfield = 2 := by
      change Module.finrank ℚ (IntermediateField.fixedField (Subgroup.zpowers σ)) = 2
      omega
    rw [← he]
    exact h3
end GlobalTheory.GO.EighthRoots
