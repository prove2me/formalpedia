-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalarFramePf.scalar_frame_w_zero_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:28:27.105575+00:00
-- url     : https://prove2.me/submissions/41a29e22-80a4-4e5a-b0a7-cfa9e1b5c5f5

import Mathlib
import Definitions.hex_d6.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfC
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
import Theorems.hex_c5.hex_1d.Thm_Formalism_L2_SG_Pf_ScalarFramePf_hermitian_base_change_smul
import Theorems.hex_fd.hex_46.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_zero_of_smul
import Theorems.hex_8f.hex_37.Thm_Formalism_L2_SG_Pf_ScalarFramePf_baseChange_mem_span
import Theorems.hex_95.hex_79.Thm_Formalism_L2_SG_Pf_ScalarFramePf_mem_orthogonal_frame_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ea.hex_32.Thm_Formalism_L2_SG_Pf_ScalarFramePf_bcP_mem_X
import Theorems.hex_d4.hex_aa.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_bc
import Theorems.hex_db.hex_1b.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_bcP
import Theorems.hex_04.hex_42.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_sub_left
import Theorems.hex_6a.hex_47.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_sum_left
import Theorems.hex_21.hex_5f.Thm_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF
import Theorems.hex_e5.hex_50.Thm_Formalism_L2_SG_Pf_ScalarFramePf_vp_eq_sum
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
import Theorems.hex_28.hex_8a.Thm_P2M_Formalism_L2_SG_Pf_ScalarFramePf_isUnit_sF__4e26e0138dd4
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.ScalarFramePf
theorem _root_.solution (Λ : Submodule (𝓞 D.host.E) (VS D).V) (f g1 g2 : Fin (D.R.rS + 1) → (VS D).V)
    (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (hG : GFacts Λ f g1 g2 β) {w : Vp D p}
    (hw : w ∈ (locH Z p).W0 (fun a => sF Z p a • baseChange₂ D p (f a)) (fun b => sF' Z p b • baseChange₂ D p (g1 b))) :
    ∃ w₂ ∈ (locH Z p).W0 (fun a => sF Z p a • baseChange₂ D p (f a)) (fun b => sF' Z p b • baseChange₂ D p (g2 b)),
      w - w₂ ∈ (locH Z p).X (fun a => sF Z p a • baseChange₂ D p (f a)) ∧
      betaP p β w - w₂ ∈ (locH Z p).X (fun b => sF' Z p b • baseChange₂ D p (g2 b)) := by
  rw [mem_orthogonal_frame_iff] at hw
  have hperp : ∀ i, (locH Z p).h w (baseChange₂ D p (Sum.elim f g1 i)) = 0 := by
    rintro (a | b)
    · exact h_zero_of_smul Z p (isUnit_sF Z p a) (hw.1 a)
    · exact h_zero_of_smul Z p (isUnit_sF' Z p b) (hw.2 b)
  choose u hu hpu using fun j => hG.proj ((VS D).frame j)

  set U : Vp D p := ∑ j, w j • baseChange₂ D p (u j) with hU
  set Hh : Vp D p := ∑ j, w j • baseChange₂ D p ((VS D).frame j - u j) with hHh
  have hw_eq : w = U + Hh := by
    conv_lhs => rw [vp_eq_sum p w]
    rw [hU, hHh, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add, ← map_add, add_sub_cancel]
  have hHperp : ∀ i, (locH Z p).h Hh (baseChange₂ D p (Sum.elim f g1 i)) = 0 := by
    intro i
    rw [hHh, h_sum_left]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hermitian_base_change_smul, brS, hpu j i, map_zero, mul_zero]
  have hUperp : ∀ i, (locH Z p).h U (baseChange₂ D p (Sum.elim f g1 i)) = 0 := by
    intro i
    have e : U = w - Hh := by rw [hw_eq]; abel
    rw [e, h_sub_left, hperp i, hHperp i, sub_zero]
  have hUspan : U ∈ Submodule.span (D.s.atP p).Ep (Set.range fun i => baseChange₂ D p (Sum.elim f g1 i)) :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (baseChange_mem_span p _ (hu j))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hUspan
  have hU0 : U = 0 := by
    set G0 := Matrix.of fun i k => brS (VS D) (Sum.elim f g1 i) (Sum.elim f g1 k) with hG0
    have hvm : Matrix.vecMul c ((D.s.atP p).ιE.mapMatrix G0) = 0 := by
      funext k
      have := hUperp k
      rw [← hc, h_sum_left] at this
      simp only [hermitian_base_change_smul] at this
      simpa [Matrix.vecMul, dotProduct, hG0] using this
    have hdet : IsUnit ((D.s.atP p).ιE.mapMatrix G0).det := by
      rw [← RingHom.map_det]
      exact (isUnit_iff_ne_zero.2 hG.gram).map _
    have hc0 : c = 0 := by
      have h1 := congrArg (fun v => Matrix.vecMul v ((D.s.atP p).ιE.mapMatrix G0)⁻¹) hvm
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one,
        Matrix.zero_vecMul] at h1
      exact h1
    rw [← hc, hc0]
    simp
  have hw' : w = Hh := by rw [hw_eq, hU0, zero_add]
  have hperp1 : ∀ j, ∀ i, (VS D).hT (Sum.elim f g1 i) ((VS D).frame j - u j) = 0 := fun j i => hpu j i
  choose x2 hx2 using fun j => hG.theta ((VS D).frame j - u j) (hperp1 j)
  refine ⟨∑ j, w j • baseChange₂ D p (x2 j), ?_, ?_, ?_⟩
  · rw [mem_orthogonal_frame_iff]
    constructor
    · intro a
      rw [h_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h_bcP, brS, show (VS D).hT (f a) (x2 j) = 0 from (hx2 j).1 (Sum.inl a), map_zero, mul_zero]
    · intro b
      rw [h_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [h_bcP, brS, show (VS D).hT (g2 b) (x2 j) = 0 from (hx2 j).1 (Sum.inr b), map_zero, mul_zero]
  · have e : w - ∑ j, w j • baseChange₂ D p (x2 j) = ∑ j, w j • baseChange₂ D p ((VS D).frame j - u j - x2 j) := by
      nth_rewrite 1 [hw']
      rw [hHh, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← smul_sub, ← map_sub]
    rw [e]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (bcP_mem_X Z p f (sF Z p) (isUnit_sF Z p) (hx2 j).2.1)
  · have e : betaP p β w - ∑ j, w j • baseChange₂ D p (x2 j) =
        ∑ j, w j • baseChange₂ D p (β ((VS D).frame j - u j) - x2 j) := by
      nth_rewrite 1 [hw']
      rw [hHh, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, betaP_bc, ← smul_sub, ← map_sub]
    rw [e]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (bcP_mem_X Z p g2 (sF' Z p) (isUnit_sF' Z p) (hx2 j).2.2)
end Formalism.L2.SG.Pf.ScalarFramePf
