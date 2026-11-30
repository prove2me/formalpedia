-- Prove2me | solution 1 for Formalism.MainNotions.S.Inh.amp_locOk_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:40:32.518812+00:00
-- url     : https://prove2.me/submissions/ff75cd02-db12-4baa-a6fd-5b295e88e522

import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Theorems.hex_27.hex_c6.Thm_Formalism_MainNotions_S_Inh_amp_z_exists
import Theorems.hex_7c.hex_3b.Thm_Formalism_MainNotions_S_Inh_amp_stdHyp_sat
import Theorems.hex_2f.hex_73.Thm_Formalism_MainNotions_S_Inh_amp_locBessel_exists_of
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Inh
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB
namespace Formalism.MainNotions.S.Inh
theorem _root_.solution (D : D7) (Ch Cg : ℝ) (hCh : 0 ≤ Ch) (H : amp_HRepD D) :
    (∃ (L : LocBessel D.R.k D.R.rS) (b : ℝ), LocOk D Ch Cg L L.lam 1 b 1 ∧ L.u = L.u') ∧
    (∃ (L : LocBessel D.R.k D.R.rS) (b : ℝ), LocOk D Ch Cg L L.lam 1 b 1 ∧ L.u ≠ L.u') := by
  have hk : 4 ≤ D.R.k := by have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  obtain ⟨lam, u, u', b, hu, hu', hS1, hne, hS2⟩ := amp_stdHyp_sat Ch Cg hCh D.R.k D.R.rS hk (epsSH D.R)
  obtain ⟨z, hzW, hzT⟩ := amp_z_exists D.R.k D.R.rS 1 zero_le_one
  have hz0 : 0 < Tz D.R.k D.R.rS z := by rw [hzT]; exact one_pos
  have hlam : IsHCParam lam := hS1.1
  have hk1 : 1 ≤ D.R.k := by omega
  have mk : ∀ v : Fin D.R.k → ℝ, IsHCParam v → StdHyp Ch Cg D.R.k D.R.rS (epsSH D.R) lam u v 1 1 1 b →
      ∃ L : LocBessel D.R.k D.R.rS, LocOk D Ch Cg L L.lam 1 b 1 ∧ L.u = u ∧ L.u' = v := by
    intro v hv hSv
    obtain ⟨L, hLε, hLlam, hLz, hLz', hLu, hLu', hLc, hLκ⟩ := amp_locBessel_exists_of (epsSH D.R) lam z z u v
      (cOfDpsi ((1 : ℝ) : ℂ)) 1 hlam ⟨hzW, hz0⟩ ⟨hzW, hz0⟩ (H.1 lam hlam) (H.2.1 z u hzW hz0 hu)
      (H.2.1 z v hzW hz0 hv) (H.2.2 z hzW hz0) (H.2.2 z hzW hz0)
    refine ⟨L, ⟨hk1, hLε, hLc, ?_, ?_, ?_, ?_, ?_⟩, hLu, hLu'⟩
    · rw [hLκ]; exact one_pos
    · rw [hLκ]; exact ENNReal.one_ne_top
    · rw [hLlam, hLu, hLu', hLz, hLz', hLε, hzT]; simpa using hSv
    · rw [hLz, hzT]; simp
    · rw [hLz', hzT]; simp
  obtain ⟨L1, h1, h1u, h1u'⟩ := mk u hu hS1
  obtain ⟨L2, h2, h2u, h2u'⟩ := mk u' hu' hS2
  exact ⟨⟨L1, b, h1, by rw [h1u, h1u']⟩, ⟨L2, b, h2, by rw [h2u, h2u']; exact hne⟩⟩
end Formalism.MainNotions.S.Inh
