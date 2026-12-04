-- Prove2me | solution 1 for GlobalTheory.Hk3.class_fixed_phase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:41:31.040486+00:00
-- url     : https://prove2.me/submissions/6039011e-b038-4904-81fe-9aed6ba212d3

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_95.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependentStatement
import Definitions.hex_0f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeisenbergTranslateFixedIntegralUnitary
import Theorems.hex_bf.hex_9c.Thm_GlobalTheory_Hk3_HoweFix_eq_zero_of_mem_compl
import Theorems.hex_9a.hex_b9.Thm_GlobalTheory_Hk3_HoweFix_rho_mem_span_of_mk_eq
import Theorems.hex_4d.hex_cf.Thm_P2M_GlobalTheory_Hk3_HoweFix_om_rho__feb30a10aaca
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_T_latticeModel_vacuumTranslate_classes_independent
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open GlobalTheory GlobalTheory.Hk3
open Formalism.UG GlobalTheory.Hk3.HoweDuality GlobalTheory.Hk3.HoweFix
namespace GlobalTheory.Hk3
theorem _root_.solution : ∀ (L : Type) [Field L] [CharZero L] [Valued L (WithZero (Multiplicative ℤ))] [CompleteSpace L] (ϖ : L) (σ : L →+* L) (q : ℕ) (δ : L)
    (n n' : ℕ) (JS : GL (Fin n) L) (JT : GL (Fin n') L) (ψ : AddChar L ℂ) (M : Type) [AddCommGroup M] [Module ℂ M]
    (ρ : Matrix (Fin n') (Fin n) L → Module.End ℂ M)
    (ω : Formalism.UG.UJ σ (JS : Matrix (Fin n) (Fin n) L) × Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L) →* Module.End ℂ M),
    GlobalTheory.Hk3.LocPair ϖ σ q δ JS JT ψ ρ ω → ∀ s : M, GlobalTheory.Hk3.LocVac ρ s → ∀ x : Matrix (Fin n') (Fin n) L,
    (∃ w : M, w ≠ 0 ∧ (∀ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L),
        (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) → ω (1, h) w = w) ∧
      w ∈ Submodule.span ℂ {v : M | ∃ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L), (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) ∧
          v = ρ (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x) s}) →
    ρ x s ≠ 0 ∧ ∀ h : Formalism.UG.UJ σ (JT : Matrix (Fin n') (Fin n') L), (h : GL (Fin n') L) ∈ Formalism.UG.GLint (Fin n') (Formalism.UG.intL L) →
      (∀ i j, ((((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x - x) i j ∈ Formalism.UG.intL L)) →
      ρ (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x) s = ρ x s := by
  intro L _ _ _ _ ϖ σ q δ n n' JS JT ψ M _ _ ρ ω hP s hs x hw
  obtain ⟨w, hw0, hwf, hwm⟩ := hw
  classical
  letI := actCl (b := n) σ (JT : Matrix (Fin n') (Fin n') L)
  let V : (Matrix (Fin n') (Fin n) L ⧸ intMat L n' n) → Submodule ℂ M := fun c =>
    Submodule.span ℂ {w : M | ∃ y : Matrix (Fin n') (Fin n) L,
      (QuotientAddGroup.mk y : Matrix (Fin n') (Fin n) L ⧸ intMat L n' n) = c ∧ w = ρ y s}
  let P : (Matrix (Fin n') (Fin n) L ⧸ intMat L n' n) → Submodule ℂ M := fun c => ⨆ (j) (_ : j ≠ c), V j
  let π : KInt σ (JT : Matrix (Fin n') (Fin n') L) → Module.End ℂ M :=
    fun k => ω (1, (k : UJ σ (JT : Matrix (Fin n') (Fin n') L)))
  have hind : iSupIndep V := GlobalTheory.T.latticeModel_vacuumTranslate_classes_independent L ϖ σ q δ n n' JS JT ψ M ρ ω hP s hs
  have hsmul : ∀ (k : KInt σ (JT : Matrix (Fin n') (Fin n') L)) (y : Matrix (Fin n') (Fin n) L),
      k • (QuotientAddGroup.mk y : Matrix (Fin n') (Fin n) L ⧸ intMat L n' n) =
        QuotientAddGroup.mk ((((k : UJ σ (JT : Matrix (Fin n') (Fin n') L)) : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * y) :=
    fun _ _ => rfl
  have hmemV : ∀ y, ρ y s ∈ V (QuotientAddGroup.mk y) := fun y => Submodule.subset_span ⟨y, rfl, rfl⟩
  have hVle : ∀ y, V (QuotientAddGroup.mk y) ≤ Submodule.span ℂ {ρ y s} := by
    intro y
    refine Submodule.span_le.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact rho_mem_span_of_mk_eq hP hs hz
  have hπV : ∀ k c, ∀ v ∈ V c, π k v ∈ V (k • c) := by
    intro k c v hv
    have hle : (V c).map (π k) ≤ V (k • c) := by
      rw [Submodule.map_span]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨_, ⟨y, rfl, rfl⟩, rfl⟩
      show ω (1, (k : UJ σ (JT : Matrix (Fin n') (Fin n') L))) (ρ y s) ∈ _
      rw [om_rho' hP hs _ (Subgroup.mem_comap.1 k.2), hsmul]
      exact hmemV _
    exact hle (Submodule.mem_map_of_mem hv)
  have hπP : ∀ k c, ∀ v ∈ P c, π k v ∈ P (k • c) := by
    intro k c v hv
    have hle : (P c).map (π k) ≤ P (k • c) := by
      simp only [P, Submodule.map_iSup]
      refine iSup₂_le fun j hj => ?_
      refine Submodule.map_le_iff_le_comap.2 fun v hv => ?_
      exact le_iSup₂_of_le (f := fun j (_ : j ≠ k • c) => V j) (k • j) (fun e => hj (smul_left_cancel k e)) le_rfl
        (hπV k j v hv)
    exact hle (Submodule.mem_map_of_mem hv)
  have hinv : ∀ (k : KInt σ (JT : Matrix (Fin n') (Fin n') L)) v, π k⁻¹ (π k v) = v := by
    intro k v
    show ω (1, ((k⁻¹ : KInt σ (JT : Matrix (Fin n') (Fin n') L)) : UJ σ (JT : Matrix (Fin n') (Fin n') L)))
      (ω (1, (k : UJ σ (JT : Matrix (Fin n') (Fin n') L))) v) = v
    rw [← Module.End.mul_apply, ← map_mul]
    simp only [Prod.mk_mul_mk, one_mul]
    rw [← Subgroup.coe_mul, inv_mul_cancel, Subgroup.coe_one, ← Prod.one_eq_mk, map_one]
    rfl
  have hfixK : ∀ k, π k w = w := fun k => hwf k (Subgroup.mem_comap.1 k.2)
  have huniq : ∀ c a b a' b', a ∈ V c → b ∈ P c → a' ∈ V c → b' ∈ P c → a + b = a' + b' → a = a' := by
    intro c a b a' b' ha hb ha' hb' he
    have h1 : a - a' ∈ V c := sub_mem ha ha'
    have h2 : a - a' ∈ P c := by
      have e : a - a' = b' - b := by rw [sub_eq_sub_iff_add_eq_add, he, add_comm]
      rw [e]; exact sub_mem hb' hb
    exact sub_eq_zero.1 ((Submodule.disjoint_def.1 (hind c)) _ h1 h2)
  have hwO : w ∈ ⨆ k : KInt σ (JT : Matrix (Fin n') (Fin n') L), V (k • QuotientAddGroup.mk x) := by
    refine (Submodule.span_le.2 ?_) hwm
    rintro _ ⟨h, hh, rfl⟩
    refine Submodule.mem_iSup_of_mem (⟨h, hh⟩ : KInt σ (JT : Matrix (Fin n') (Fin n') L)) ?_
    rw [hsmul]
    exact hmemV _
  have hwAll : w ∈ ⨆ c, V c := (iSup_le fun k => le_iSup V _) hwO
  obtain ⟨d, hd⟩ : ∃ d, w ∉ P d := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨F, hF⟩ := (Submodule.mem_iSup_iff_exists_finset).1 hwAll
    exact hw0 (eq_zero_of_mem_compl hind F w hF hcon)
  obtain ⟨k, hk⟩ : ∃ k : KInt σ (JT : Matrix (Fin n') (Fin n') L), k • QuotientAddGroup.mk x = d := by
    by_contra hcon
    push_neg at hcon
    exact hd ((iSup_le fun k => le_iSup₂_of_le (f := fun j (_ : j ≠ d) => V j) (k • QuotientAddGroup.mk x) (hcon k) le_rfl) hwO)
  have hsplit : w ∈ V d ⊔ P d := by
    have e := iSup_split_single V d
    rw [e] at hwAll
    exact hwAll
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hsplit
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_add] at hab
    exact hd (hab ▸ hb)
  have hkd : k⁻¹ • d = QuotientAddGroup.mk x := by rw [← hk, inv_smul_smul]
  have ha' : π k⁻¹ a ∈ V (QuotientAddGroup.mk x) := hkd ▸ hπV k⁻¹ d a ha
  have hb' : π k⁻¹ b ∈ P (QuotientAddGroup.mk x) := hkd ▸ hπP k⁻¹ d b hb
  have hwab' : w = π k⁻¹ a + π k⁻¹ b := by rw [← map_add, hab, hfixK]
  have ha'0 : π k⁻¹ a ≠ 0 := by
    intro e
    apply ha0
    have := hinv k⁻¹ a
    rw [inv_inv, e, map_zero] at this
    exact this.symm
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 (hVle x ha')
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hα
    exact ha'0 hα.symm
  have hρ0 : ρ x s ≠ 0 := by
    intro e
    rw [e, smul_zero] at hα
    exact ha'0 hα.symm
  refine ⟨hρ0, fun h hh hhx => ?_⟩
  let kh : KInt σ (JT : Matrix (Fin n') (Fin n') L) := ⟨h, hh⟩
  have hcl : kh • (QuotientAddGroup.mk x : Matrix (Fin n') (Fin n) L ⧸ intMat L n' n) = QuotientAddGroup.mk x := by
    rw [hsmul]
    refine QuotientAddGroup.eq.2 ?_
    have := neg_mem (show ((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x - x ∈ intMat L n' n from hhx)
    simpa [neg_sub, sub_eq_neg_add, add_comm] using this
  have e1 : π kh (π k⁻¹ a) = π k⁻¹ a := by
    refine huniq (QuotientAddGroup.mk x) _ (π kh (π k⁻¹ b)) _ (π k⁻¹ b)
      (hcl ▸ hπV kh _ _ ha') (hcl ▸ hπP kh _ _ hb') ha' hb' ?_
    rw [← map_add, ← hwab']
    exact hfixK kh
  rw [← hα, map_smul] at e1
  have e2 : π kh (ρ x s) = ρ (((h : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * x) s := om_rho' hP hs h hh x
  rw [e2] at e1
  exact smul_right_injective M hα0 e1
end GlobalTheory.Hk3
