-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.cleaning_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:45.158988+00:00
-- url     : https://prove2.me/submissions/24f4913b-70a0-48c7-b058-c59fbcf11863

import Definitions.hex_a5.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TestSideExplicitIdentification
import Definitions.hex_a4.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OneSidedLemma4OfAdmittedTheoremII
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Theorems.hex_29.hex_16.Thm_Formalism_MainNotions_G_LatticeSystems_theta_kernel_expansion
import Theorems.hex_c6.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_divisibility_of_field_lemma
import Theorems.hex_9f.hex_d2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_lemma_holds
import Theorems.hex_d1.hex_f3.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_segment_statement_holds
import Theorems.hex_42.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_splitting_package_holds
import Theorems.hex_6d.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_theta_kernel_expansion
import Theorems.hex_d7.hex_d5.Thm_Formalism_MainNotions_G_symbolGeneratorData_classMap_estimate_of_admissible


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution : ∃ C : ℝ, 1 ≤ C ∧ ∀ (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ), tableLineDegreeFive.admitted D CLa Ck Crk Cdeg →
    SourceCleaning.aux₃ D C (C + 1) C := by
  obtain ⟨C, hC, H⟩ := Formalism.MainNotions.G.symbolGeneratorData.classMap_estimate_of_admissible
  refine ⟨C, hC, fun D CLa Ck Crk Cdeg hA => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h15, h16, h17, h18, _, h20, h21, _⟩ := hA
  exact ⟨WittFrameLocaliserOrders.theta_kernel_expansion D, WittFrameLocaliserOrders.splitting_package_holds D, WittFrameLocaliserOrders.segment_statement_holds D, WittFrameLocaliserOrders.order_lemma_holds D,
    WittFrameLocaliserOrders.divisibility_of_field_lemma D h21, H D h15 h16 h17 h18 h20 h21⟩
end Formalism.MainNotions.TestSideCounting
