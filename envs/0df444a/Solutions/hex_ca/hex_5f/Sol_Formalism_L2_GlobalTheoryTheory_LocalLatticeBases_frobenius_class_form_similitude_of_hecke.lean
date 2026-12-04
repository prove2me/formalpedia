-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobenius_class_form_similitude_of_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:50:34.372297+00:00
-- url     : https://prove2.me/submissions/272c3ef8-e150-4540-ba71-5c509b16f437

import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_7a.hex_04.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondPreservesForms
import Definitions.hex_fc.hex_b1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiamondCommDistinctPlaces
import Definitions.hex_eb.hex_f1.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusIdentitiesNoKernelOfClauses
import Definitions.hex_ca.hex_23.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrameTranslate
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Theorems.hex_63.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_eq_D_gauss_of_dilation
import Theorems.hex_93.hex_19.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_gauss_sum_preserves_ramified
import Theorems.hex_11.hex_5d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_form_smul_left
import Theorems.hex_60.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_form_smul_right
import Theorems.hex_bf.hex_ae.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_form_sum_left
import Theorems.hex_92.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_class_form_sum_right
import Theorems.hex_17.hex_e8.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_gauss_sum_commute_dual
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f4.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_DiaMul_tied
import Theorems.hex_5f.hex_40.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_gs_gsD_of_diaMul
import Theorems.hex_6e.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_two_le_rank_of_level
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Classical Finset
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 2000000
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hL : DnDilLoc Tf) (i : ℕ) (hi : i ≤ D.R.m) (v : (D.mem u).A.vT)
    (h1c : ∀ φ ∈ (D.fm u).Fi i, ∀ ψ ∈ (D.fm u).Fi i,
      (D.fm u).ipC i (Formalism.MainNotions.product_first_zeroth_parts.Uop D u i v φ) ψ = (D.fm u).ipC i φ (Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v ψ))
    (hUD : ∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i,
      Formalism.MainNotions.product_first_zeroth_parts.Uop D u i v (Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v φ) = ((D.mem u).A.T : ℂ) ^ (D.R.N i - 1) • φ)
    (hDm : ∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i, Formalism.MainNotions.product_first_zeroth_parts.Dop D u i v φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i)
    (hAdj : ∀ (a : ((D.mem u).A.Fv v)ˣ), ∀ φ ∈ (D.fm u).Fi i, ∀ ψ ∈ (D.fm u).Fi i,
      (D.fm u).ipC i (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a φ) ψ = (D.fm u).ipC i φ (Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a⁻¹ ψ)) :
    ∀ φ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i, ∀ ψ ∈ Formalism.MainNotions.product_first_zeroth_parts.MramI D u i,
      (D.fm u).ipC i (Formalism.MainNotions.product_first_zeroth_parts.FFop D u i v φ) (Formalism.MainNotions.product_first_zeroth_parts.FFop D u i v ψ) =
        ((D.mem u).A.T : ℂ) ^ D.R.N i * (D.fm u).ipC i φ ψ := by
  intro φ hφ ψ hψ
  have hφF : φ ∈ (D.fm u).Fi i := (Submodule.mem_inf.1 hφ).1
  have hψF : ψ ∈ (D.fm u).Fi i := (Submodule.mem_inf.1 hψ).1
  have hGφ := gauss_sum_preserves_ramified Tf i hi v φ hφ
  have hGψ := gauss_sum_preserves_ramified Tf i hi v ψ hψ
  have hNψ : Formalism.MainNotions.product_first_zeroth_parts.Nm D u i v ψ = 0 := by
    have h2 := (Submodule.mem_inf.1 hψ).2
    rw [Submodule.mem_iInf] at h2
    exact LinearMap.mem_ker.1 (h2 v)
  rw [frobenius_eq_D_gauss_of_dilation Tf hL i hi v φ hφ, frobenius_eq_D_gauss_of_dilation Tf hL i hi v ψ hψ,
    ← h1c _ (Submodule.mem_inf.1 (hDm _ hGφ)).1 _ (Submodule.mem_inf.1 hGψ).1, hUD _ hGφ, class_form_smul_left]
  have hadj : (D.fm u).ipC i (Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v φ) (Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v ψ) =
      (D.fm u).ipC i φ (Formalism.MainNotions.product_first_zeroth_parts.GsD D u i v (Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v ψ)) := by
    have hGψF := (Submodule.mem_inf.1 hGψ).1
    conv_lhs => rw [show Formalism.MainNotions.product_first_zeroth_parts.Gs D u i v φ = ∑ a : ((D.mem u).A.Fv v)ˣ,
      (D.mem u).A.psiT v (a : (D.mem u).A.Fv v) • Formalism.MainNotions.product_first_zeroth_parts.dia D u i v a φ by
        unfold Formalism.MainNotions.product_first_zeroth_parts.Gs; rw [LinearMap.sum_apply]; rfl]
    rw [class_form_sum_left]
    unfold Formalism.MainNotions.product_first_zeroth_parts.GsD
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply]
    rw [class_form_sum_right]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [class_form_smul_left, class_form_smul_right, hAdj a φ hφF _ hGψF, ← AddChar.map_neg_eq_conj]
  rw [hadj, gauss_sum_commute_dual Tf i hi v ψ hψF, gs_gsD_of_diaMul D u (DiaMul_tied Tf) i hi v ψ hψF, hNψ, sub_zero,
    class_form_smul_right]
  have hN2 := two_le_rank_of_level D i
  have e : D.R.N i = (D.R.N i - 1) + 1 := by omega
  conv_rhs => rw [e]
  simp only [map_pow, map_natCast]
  ring
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
