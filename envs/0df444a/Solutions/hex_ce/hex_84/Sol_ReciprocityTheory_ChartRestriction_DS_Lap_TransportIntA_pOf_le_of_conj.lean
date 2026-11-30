-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA.pOf_le_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:50:53.168896+00:00
-- url     : https://prove2.me/submissions/01c625fc-1efc-4bf8-8811-4236ab732508

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_42.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_IsInfUnitary
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Theorems.hex_d9.hex_d9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_extL_injective
import Theorems.hex_2a.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_form_conj
import Theorems.hex_15.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_jm_ext_pos
import Theorems.hex_71.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportIntA_jm_ext_neg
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


section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA
private theorem pq_lemma {n : ℕ} (η : Fin n → Bool) : pOf η + qOf η = n := by
  classical
  unfold pOf qOf
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun a _ h1 h2 => by simp_all)]
  have hu : (Finset.univ.filter fun a => η a = true) ∪ (Finset.univ.filter fun a => η a = false) =
      Finset.univ := by
    ext a
    cases h : η a <;> simp [h]
  rw [hu, Finset.card_univ, Fintype.card_fin]
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA
theorem _root_.solution {n : ℕ} (ε ε' : Fin n → Bool) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hQ : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.REAL.Jm ε') : pOf ε' ≤ pOf ε := by
  classical
  by_contra hlt
  push_neg at hlt
  let f1 : ({i // ε' i = true} → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    Q.mulVecLin ∘ₗ extL (fun i => ε' i = true)
  let f2 := extL (fun i : Fin n => ε i = false)
  have hpos : ∀ u, extL (fun i => ε' i = true) u ≠ 0 →
      0 < star (Q *ᵥ extL (fun i => ε' i = true) u) ⬝ᵥ
        (Formalism.REAL.Jm ε *ᵥ (Q *ᵥ extL (fun i => ε' i = true) u)) := by
    intro u hu
    rw [form_conj, hQ, jm_ext_pos]
    exact Matrix.dotProduct_star_self_pos_iff.2 hu
  have hf1 : Function.Injective f1 := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hne
    have hz : extL (fun i => ε' i = true) u ≠ 0 := fun h =>
      hne (extL_injective _ (by rw [h, map_zero]))
    have h := hpos u hz
    have hu' : Q *ᵥ extL (fun i => ε' i = true) u = 0 := hu
    rw [hu'] at h
    simp at h
  have hf2 : Function.Injective f2 := extL_injective _
  have hr1 : Module.finrank ℂ (LinearMap.range f1) = pOf ε' := by
    rw [LinearMap.finrank_range_of_inj hf1, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    rfl
  have hr2 : Module.finrank ℂ (LinearMap.range f2) = qOf ε := by
    rw [LinearMap.finrank_range_of_inj hf2, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]
    rfl
  have hpq := pq_lemma ε
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f1) (LinearMap.range f2)
  rw [hr1, hr2] at hsum
  have hle : Module.finrank ℂ ↥(LinearMap.range f1 ⊔ LinearMap.range f2) ≤ n := by
    have h := Submodule.finrank_le (LinearMap.range f1 ⊔ LinearMap.range f2)
    rwa [Module.finrank_fin_fun] at h
  have hne : LinearMap.range f1 ⊓ LinearMap.range f2 ≠ ⊥ := by
    intro hbot
    rw [hbot] at hsum
    simp at hsum
    omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨hy1, hy2⟩ := Submodule.mem_inf.1 hy
  obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hy1
  obtain ⟨w, hw⟩ := LinearMap.mem_range.1 hy2
  have hu' : Q *ᵥ extL (fun i => ε' i = true) u = y := hu
  have hw' : extL (fun i => ε i = false) w = y := hw
  have hz : extL (fun i => ε' i = true) u ≠ 0 := fun h => by
    rw [h, Matrix.mulVec_zero] at hu'
    exact hy0 hu'.symm
  have h1 := hpos u hz
  rw [hu', ← hw', jm_ext_neg, hw', dotProduct_neg] at h1
  have h2 : 0 < star y ⬝ᵥ y := Matrix.dotProduct_star_self_pos_iff.2 hy0
  have h3 := add_pos h2 h1
  rw [add_neg_cancel] at h3
  exact lt_irrefl _ h3
end ReciprocityTheory.ChartRestriction.DS.Lap.TransportIntA
