-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Psplit.split_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:55:33.133371+00:00
-- url     : https://prove2.me/submissions/96c21976-3419-4246-9a71-84fca5502d32

import Definitions.hex_29.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_LocChi
import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_a6.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_ExistsClopenSep
import Theorems.hex_0c.hex_d5.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_exists_clopens
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_6a.hex_a7.Thm_GroundTheory_Automorphic_Whittaker_indicator_mul_mem
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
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


section
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
namespace PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
section Sep
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
variable [SigmaCompactSpace X]
end Sep
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
private theorem comp_act_mem_supportedIn_univ (g : GL (Fin n) k) {f : Sp k n → ℂ}
    (hf : f ∈ supportedIn (univ : Set (Sp k n))) :
    (fun p => f (act g p)) ∈ supportedIn (univ : Set (Sp k n)) := by
  have hc : ∀ h : GL (Fin n) k, Continuous (act h : Sp k n → Sp k n) := by
    intro h
    unfold act
    exact ((continuous_const.matrix_mul continuous_fst).matrix_mul continuous_const).prodMk
      (continuous_const.matrix_mulVec continuous_snd)
  let e : Sp k n ≃ₜ Sp k n :=
    { toFun := act g
      invFun := act g⁻¹
      left_inv := fun p => by rw [← Nil.Orb.act_mul, inv_mul_cancel, Nil.Orb.act_one]
      right_inv := fun p => by rw [← Nil.Orb.act_mul, mul_inv_cancel, Nil.Orb.act_one]
      continuous_toFun := hc g
      continuous_invFun := hc g⁻¹ }
  have h := (compHomeoL e ⟨f, hf.1⟩).property
  rw [coe_compHomeoL] at h
  exact ⟨h, subset_univ _⟩
end PositivityTheory.RgUd.TP.Loc.Psplit
end
end

set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker Set
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Psplit
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Loc.Psplit
theorem _root_.solution : PositivityTheory.RgUd.TP.Loc.Split k := by
  intro n Z m F hF hd ξ hsupp hinv
  obtain ⟨W, hW, hWd, hWF⟩ := exists_clopens F (fun i => (hF i).1) hd
  have hWp : ∀ i, IsClopen (W i ×ˢ (univ : Set (Fin n → k))) := fun i => (hW i).1.prod isClopen_univ
  let mul : Set (Sp k n) → (Sp k n → ℂ) →ₗ[ℂ] (Sp k n → ℂ) := fun A =>
    { toFun := fun f p => A.indicator 1 p * f p
      map_add' := fun f g => by
        funext p
        simp only [Pi.add_apply, mul_add]
      map_smul' := fun c f => by
        funext p
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hmul : ∀ A f p, mul A f p = A.indicator 1 p * f p := fun _ _ _ => rfl
  have hind : ∀ (A : Set (Sp k n)) p, p ∈ A → A.indicator (1 : Sp k n → ℂ) p = 1 :=
    fun A p h => by simp [h]
  have hind0 : ∀ (A : Set (Sp k n)) p, p ∉ A → A.indicator (1 : Sp k n → ℂ) p = 0 :=
    fun A p h => by simp [h]
  refine ⟨fun i => ξ ∘ₗ mul (W i ×ˢ univ), fun i => ⟨?_, ?_⟩, ?_⟩
  · intro f hf hf0
    simp only [LinearMap.comp_apply]
    apply hsupp _ (indicator_mul_mem (hWp i) hf)
    rintro ⟨x, v⟩ ⟨hx, -⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    by_cases hij : i = j
    · subst hij
      show _ * f (x, v) = 0
      rw [hf0 (x, v) ⟨hj, mem_univ _⟩, mul_zero]
    · show _ * _ = 0
      rw [hind0 (W i ×ˢ univ) (x, v) (fun h => disjoint_left.1 (hWF i j hij) h.1 hj), zero_mul]
  · intro g hg f hf
    simp only [LinearMap.comp_apply]
    have hfg := comp_act_mem_supportedIn_univ g hf
    have h1 : ξ (fun p => mul (W i ×ˢ univ) f (act g p)) = ξ (mul (W i ×ˢ univ) f) :=
      hinv g hg _ (indicator_mul_mem (hWp i) hf)
    rw [← h1, ← sub_eq_zero, ← map_sub]
    apply hsupp
    · exact sub_mem (indicator_mul_mem (hWp i) hfg) (comp_act_mem_supportedIn_univ g (indicator_mul_mem (hWp i) hf))
    · rintro ⟨x, v⟩ ⟨hx, -⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      have hgx := (hF j).2 g hg x hj
      simp only [Pi.sub_apply, hmul]
      have e : (W i ×ˢ (univ : Set (Fin n → k))).indicator (1 : Sp k n → ℂ) (x, v) =
          (W i ×ˢ (univ : Set (Fin n → k))).indicator 1 (act g (x, v)) := by
        by_cases hij : i = j
        · subst hij
          rw [hind (W i ×ˢ univ) (x, v) ⟨(hW i).2 hj, mem_univ _⟩,
            hind (W i ×ˢ univ) (act g (x, v)) ⟨(hW i).2 hgx, mem_univ _⟩]
        · rw [hind0 (W i ×ˢ univ) (x, v) (fun h => disjoint_left.1 (hWF i j hij) h.1 hj),
            hind0 (W i ×ˢ univ) (act g (x, v)) (fun h => disjoint_left.1 (hWF i j hij) h.1 hgx)]
      rw [e, sub_self]
  · intro f hf
    simp only [LinearMap.comp_apply]
    rw [← sub_eq_zero, ← map_sum, ← map_sub]
    apply hsupp
    · exact sub_mem hf (sum_mem fun i _ => indicator_mul_mem (hWp i) hf)
    · rintro ⟨x, v⟩ ⟨hx, -⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single j]
      · rw [hmul, hind (W j ×ˢ univ) (x, v) ⟨(hW j).2 hj, mem_univ _⟩, one_mul, sub_self]
      · intro i _ hij
        rw [hmul, hind0 (W i ×ˢ univ) (x, v)
          (fun h => disjoint_left.1 (hWd i j hij) h.1 ((hW j).2 hj)), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ j) h
end PositivityTheory.RgUd.TP.Loc.Psplit
