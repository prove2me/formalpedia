-- Prove2me | solution 1 for LateralTheory.E.RelativeTruncationSingleDegree.etale_relK_single_degree_pieces_of_piece_and_filtration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T16:15:32.202366+00:00
-- url     : https://prove2.me/submissions/1da986b8-8b6f-41a7-98ce-783c43ec3991

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_7d.hex_b3.Def_Development_EtaleCohomology_EtaleSheaves_TruncKerPf
import Definitions.hex_24.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_DescIntPf
import Definitions.hex_5f.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_FiltGenPf
import Definitions.hex_d7.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_DiscLvlPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
import Definitions.hex_a8.hex_52.Def_Development_EtaleCohomology_EtaleSheaves_LeafConeExactPf
import Definitions.hex_a8.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanRelations
import Theorems.hex_68.hex_b9.Thm_LateralTheory_E_RelativeTruncationSingleDegree_sub_of
import Theorems.hex_a5.hex_ab.Thm_LateralTheory_E_RelativeTruncationSingleDegree_rel_of
import Theorems.hex_9b.hex_a1.Thm_LateralTheory_E_RelativeTruncationSingleDegree_pull_fgt
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_8e.hex_21.Thm_LateralTheory_E_CechFiltPf_CechFilt_of_disc_shift_filtGen
import Theorems.hex_2f.hex_f2.Thm_LateralTheory_E_DiscLvlPf_DiscLvl_of
import Theorems.hex_7a.hex_46.Thm_LateralTheory_E_FiltGenPf_FiltGen_of
import Theorems.hex_12.hex_18.Thm_LateralTheory_E_ShiftLvlPf_ShiftLvl_of
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.LeafGhostCut LateralTheory.E.DescIntPf LateralTheory.E.KernelLocalization
open LateralTheory LateralTheory.E LateralTheory.E.RelativeTruncationSingleDegree
namespace LateralTheory.E.RelativeTruncationSingleDegree
theorem _root_.solution : EtaleRelativeIsoTruncationFromLevels := by
  intro R _ F U E u n hlow h0
  refine rel_of R F u n (LateralTheory.E.CechFiltPf.CechFilt_of_disc_shift_filtGen LateralTheory.E.DiscLvlPf.DiscLvl_of LateralTheory.E.ShiftLvlPf.ShiftLvl_of
    LateralTheory.E.FiltGenPf.FiltGen_of R F u n fun p => sub_of R F _ _ ?_ (pull_fgt R F _ _))
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simpa using h0
  · exact hlow p _ (by omega)
end LateralTheory.E.RelativeTruncationSingleDegree
