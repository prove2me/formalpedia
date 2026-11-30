-- Prove2me | solution 1 for Formalism.L2.etaLoc_eq_etaAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:31.238133+00:00
-- url     : https://prove2.me/submissions/4d3d6dff-1a1f-4ea5-b24d-40ddefa6713d

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_27.hex_89.Thm_Formalism_L2_psiO_injective
import Theorems.hex_d0.hex_78.Thm_Formalism_L2_map_psiO_rs
import Theorems.hex_46.hex_f1.Thm_Formalism_L2_psi_mem_sum_iff
import Theorems.hex_f0.hex_40.Thm_Formalism_L2_sum_E_le_part
import Theorems.hex_eb.hex_a7.Thm_Formalism_L2_eSum_eq
import Theorems.hex_96.hex_11.Thm_Formalism_L2_map_psiO_MtIn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_73.hex_30.Thm_Formalism_L2_NCov_length_quot_map
import Theorems.hex_20.hex_6d.Thm_Formalism_L2_NCov_length_quot_natCast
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
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hstd : HeckeStdTw T.B) (hact : PsiAct T)
    {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (G : Set (heckeAlg T.B j w →ₐ[T.B.Oc j w] T.B.Oc j w))
    (hG : ∀ x, x ∈ D.nd.Zgood i ↔ (T.ptX j w i h x).1 ∈ G) :
    D.nd.etaLoc i = NCov.etaAt (heckeAlg T.B j w) (latC T.B j w) G (D.what₂.places.resChar w) (T.mx j w i) := by
  haveI := RingHomInvPair.of_ringEquiv (T.phO j w i h)
  obtain ⟨-, e2⟩ := (D.nd.locs_mem j w i).1 h
  have hl : D.nd.l i = D.what₂.places.resChar w := by rw [← D.nd.w_l i, e2]
  have hY1 : {x | (T.ptX j w i h x).1 ∈ G} = (↑(D.nd.Zgood i) : Set (D.nd.X i)) := by
    ext x; exact (hG x).symm
  have hY2 : {x | (T.ptX j w i h x).1 ∈ Gᶜ} = (↑(D.nd.Zgood i) : Set (D.nd.X i))ᶜ := by
    ext x; simp only [Set.mem_compl_iff]; exact not_congr (hG x).symm
  have hgood : NCov.eSum (heckeAlg T.B j w) {ψ | ψ ∈ G ∧ NCov.cls ψ = T.mx j w i} =
      ⨆ x ∈ (↑(D.nd.Zgood i) : Set (D.nd.X i)), NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
    rw [eSum_eq T h G, hY1]
  have hbad : NCov.eSum (heckeAlg T.B j w) {ψ | ψ ∉ G ∧ NCov.cls ψ = T.mx j w i} =
      ⨆ x ∈ (↑(D.nd.Zgood i) : Set (D.nd.X i))ᶜ, NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1 := by
    rw [← hY2]; exact eSum_eq T h Gᶜ
  have hq : ∀ (Y : Set (D.nd.X i)) z, z ∈ (⨆ x ∈ Y, NCov.E (heckeAlg T.B j w) (T.ptX j w i h x).1) →
      ∃ y, T.Psi j w i h y = z := fun Y z hz =>
    (T.Psi_range j w i h z).1 (sum_E_le_part T h Y hz)
  have mgood := map_psiO_rs T h (D.nd.eigSum i ↑(D.nd.Zgood i)) _
    (psi_mem_sum_iff T hact h _) (hq _)
  have mbad := map_psiO_rs T h (D.nd.eigSum i (↑(D.nd.Zgood i))ᶜ) _
    (psi_mem_sum_iff T hact h _) (hq _)
  have mlat := map_psiO_MtIn T hstd h
  unfold NData.etaLoc NData.MtUp NData.MtLow NCov.etaAt
  simp only []
  rw [hgood, hbad, ← mgood, ← mbad, ← mlat, ← Submodule.map_sup, ← Submodule.map_inf _ (psiO_injective T h),
    ← Submodule.map_inf _ (psiO_injective T h)]
  unfold lenUnit
  rw [NCov.length_quot_map (T.phO j w i h) (psiO T h) (psiO_injective T h),
    NCov.length_quot_natCast (T.phO j w i h), hl]
end Formalism.L2
