-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.stmtF_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:10:49.443205+00:00
-- url     : https://prove2.me/submissions/bf16f744-4d55-461d-8d6e-8d7647bf24fd

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_91.hex_7e.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_order_bound_holds
import Theorems.hex_82.hex_bf.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_master_orbit_holds
import Theorems.hex_50.hex_7e.Thm_Formalism_MainNotions_G_TopChoiceBounds_stmtFG1_proved
import Theorems.hex_28.hex_a1.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_large_scale_conditions_hold
import Theorems.hex_b6.hex_ad.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_band_sum_holds
import Theorems.hex_d3.hex_a3.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_tops_choice_holds
import Theorems.hex_c3.hex_cc.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_tops_choice_of_mertens
import Theorems.hex_15.hex_c4.Thm_Formalism_MainNotions_G_TopChoiceBounds_family_exponent_sizes_hold
import Theorems.hex_ed.hex_a2.Thm_Formalism_MainNotions_G_TopChoiceBounds_tau_sum_family_of_mertens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C₄ : ℝ) : CornerGLContinuity.KudlaFamilyStatement Fm C₄ := by
  rintro ⟨_, h6, hM, h4, hG, _, hCN⟩
  obtain ⟨a, b⟩ := family_tops_choice_of_mertens Fm h6 hM
  exact ⟨family_master_orbit_holds Fm, family_large_scale_conditions_hold Fm, family_tops_choice_holds Fm, a, b, family_order_bound_holds Fm C₄ h4,
    family_band_sum_holds Fm hCN, (stmtFG1_proved Fm hG).1, family_exponent_sizes_hold Fm, tau_sum_family_of_mertens Fm hM, (stmtFG1_proved Fm hG).2⟩
end Formalism.MainNotions.G.TopChoiceBounds
