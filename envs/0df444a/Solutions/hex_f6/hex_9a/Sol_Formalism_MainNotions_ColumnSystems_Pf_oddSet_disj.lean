-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.oddSet_disj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:29.34236+00:00
-- url     : https://prove2.me/submissions/1e4f8218-2b9b-4ec5-89df-7c1a5fefc0ad

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Theorems.hex_1e.hex_7f.Thm_Formalism_MainNotions_ColumnSystems_Pf_cd_cases
import Theorems.hex_cf.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_ev_mono
import Theorems.hex_18.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_start_mem
import Theorems.hex_1b.hex_0a.Thm_Formalism_MainNotions_ColumnSystems_Pf_next_min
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
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
private lemma cdist_lt_segStart_of_mem_oddSet_of_ne (TT : Finset (Fin n')) (j j' : Fin (numSeg TT)) (h : j ≠ j') {s : Fin n'}
    (hs : s ∈ oddSet TT j) : cdist (segStart TT j) s < cdist (segStart TT j) (segStart TT j') := by
  have hne : segStart TT j' ≠ segStart TT j := (ev_mono TT).injective.ne (Ne.symm h)
  obtain ⟨hpos, hle⟩ := next_min TT j (segStart TT j') (start_mem TT j').1 (start_mem TT j').2 hne
  have hg : segG TT j = cdist (segStart TT j) (segNext TT j) := by
    simp only [segG, if_neg hpos.ne']
  have := (Finset.mem_filter.1 hs).2.2.2
  omega
end Formalism.MainNotions.ColumnSystems.Pf
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (TT : Finset (Fin n')) (j j' : Fin (numSeg TT)) (h : j ≠ j') :
    Disjoint (oddSet TT j) (oddSet TT j') := by
  rw [Finset.disjoint_left]
  intro s hs hs'
  have h1 := cdist_lt_segStart_of_mem_oddSet_of_ne TT j j' h hs
  have h2 := cdist_lt_segStart_of_mem_oddSet_of_ne TT j' j (Ne.symm h) hs'
  have p1 := (Finset.mem_filter.1 hs).2.2.1
  have p2 := (Finset.mem_filter.1 hs').2.2.1
  have hne : (segStart TT j).val ≠ (segStart TT j').val := fun e =>
    (ev_mono TT).injective.ne h (Fin.ext e)
  have ha := (segStart TT j).isLt
  have hb := (segStart TT j').isLt
  have hsl := s.isLt
  rcases cd_cases (segStart TT j) s with ⟨_, e1⟩ | ⟨_, e1⟩ <;>
  rcases cd_cases (segStart TT j') s with ⟨_, e2⟩ | ⟨_, e2⟩ <;>
  rcases cd_cases (segStart TT j) (segStart TT j') with ⟨_, e3⟩ | ⟨_, e3⟩ <;>
  rcases cd_cases (segStart TT j') (segStart TT j) with ⟨_, e4⟩ | ⟨_, e4⟩ <;>
  omega
end Formalism.MainNotions.ColumnSystems.Pf
