-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.framesP_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:03:47.617199+00:00
-- url     : https://prove2.me/submissions/026ef50c-7b8c-4849-aa8f-9869995f1190

import Definitions.hex_f0.hex_62.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrSep
import Definitions.hex_67.hex_cc.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrGen
import Definitions.hex_b2.hex_55.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieAll
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_49.hex_7e.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PFrames
import Theorems.hex_bc.hex_4d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_M_ne_zero
import Theorems.hex_ac.hex_cb.Thm_Formalism_BasicNotions_factXm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a4.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_frames_of_tie
import Theorems.hex_45.hex_34.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_isLat_crd
import Theorems.hex_1f.hex_be.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Fr_stepLevel0_mem
import Theorems.hex_38.hex_b3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_dualSub_eq
import Theorems.hex_cb.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_localLattice_selfDual
import Theorems.hex_bc.hex_0d.Thm_Formalism_L2_Herm_coordinate_lattice_self_dual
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
open NumberField Formalism.BasicNotions Formalism.L2.GlobalTheoryTheory.Comp
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.L2.GlobalTheoryTheory.TraceIntegrality.Fr
open Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {D : D7} (X : FullTied D) (u : D.what₂.Word)
    (hgen : GenMod (crdLat D.sp.X' D.sp.X'.L0) (Formalism.MainNotions.flipTwoThree.Tu D u * D.host.g 0 * D.host.g 1)) : FramesP X u := by
  have hsd := coordinate_lattice_self_dual D.sp.cm D.sp.X'
  have hLbd : IsLat (dualL D.sp.cm D.sp.X' (crdLat D.sp.X' D.sp.X'.L0)) := by
    rw [hsd]; exact Fr.isLat_crd _ _ D.sp.X'.standardTuple_isLattice
  have hΔ : ∀ c, Submodule.IsLattice D.host.E (Formalism.HermitianLatticesTheory.dual D.sp.X'.hT ((X.atT u).lattice₂ c)) := by
    intro c
    have h := localLattice_selfDual X u c
    have hle : Formalism.HermitianLatticesTheory.dual D.sp.X'.hT ((X.atT u).lattice₂ c) ≤ (X.atT u).lattice₂ c := by
      have h2 := h.2.2
      rw [dualSub_eq] at h2
      have h3 := AddSubgroup.relIndex_eq_one.1 h2
      intro x hx
      exact h3 hx
    have hge : (X.atT u).lattice₂ c ≤ Formalism.HermitianLatticesTheory.dual D.sp.X'.hT ((X.atT u).lattice₂ c) := by
      intro x hx
      have := h.2.1 x hx
      rw [dualSub_eq] at this
      exact this
    rw [le_antisymm hle hge]
    exact h.1
  rw [← hsd] at hgen
  obtain ⟨e, he, hsep⟩ := frames_of_tie (X.atT u).clsP hLbd hΔ _ (M_ne_zero D u) hgen
    (fun k hkU hst hcg => stepLevel0_mem hsd (X.atT u).levP _ k hkU hst hcg)
  have hr : D.sp.X'.rank = D.R.N D.R.m - 1 := by
    rw [D.sp.X'_rank, factXm D.R]; omega
  refine ⟨fun c a => e c (Fin.cast hr.symm a), fun c a => he c _, fun c c' h => hsep c c' ?_⟩
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := h
  refine ⟨γ, hγ1, hγ2, fun a => ?_⟩
  have := hγ3 (Fin.cast hr a)
  simpa using this
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
