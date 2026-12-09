-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.stmtE_of_OpNS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:37.069845+00:00
-- url     : https://prove2.me/submissions/9486e77d-52a0-4ae6-8e85-fe214c40829b

import Definitions.hex_48.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Closed
import Definitions.hex_44.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ScaleZeroIff
import Definitions.hex_97.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_LogSizeBoundLe
import Definitions.hex_bf.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePosDef
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Definitions.hex_9b.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestXiPOfNS
import Definitions.hex_1d.hex_45.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear
import Theorems.hex_fc.hex_1f.Thm_Formalism_MainNotions_TestSideCounting_restCloudB_of_op
import Theorems.hex_5a.hex_55.Thm_Formalism_MainNotions_TestSideCounting_restFlat_of_Xi
import Theorems.hex_93.hex_cc.Thm_Formalism_MainNotions_TestSideCounting_restXi_of_NS
import Theorems.hex_4e.hex_b0.Thm_Formalism_MainNotions_TestSideCounting_test_bound_of_two_halves
import Theorems.hex_ba.hex_54.Thm_Formalism_MainNotions_TestSideCounting_theorem_II_closed_of_test_bound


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
open Formalism.MainNotions.Pf14
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (h : ∀ CLa Ck Crk Cdeg : ℝ, RestTSOp D CLa Ck Crk Cdeg ∧ RestNS D CLa Ck Crk Cdeg 26 2 24 60) : tableLineDegreeFive.ClosedFormOfAdmitted D := by
  obtain ⟨C, _, H⟩ := theorem_II_closed_of_test_bound
  intro CLa Ck Crk Cdeg hA
  exact H D CLa Ck Crk Cdeg hA
    (test_bound_of_two_halves D CLa Ck Crk Cdeg C (C + 1) C 26 2 24 60
      (restCloudB_of_op D CLa Ck Crk Cdeg (h CLa Ck Crk Cdeg).1)
      (restFlat_of_Xi D CLa Ck Crk Cdeg C (C + 1) C 26 2 24 60
        (restXi_of_NS D CLa Ck Crk Cdeg 26 2 24 60 (h CLa Ck Crk Cdeg).2)))
end Formalism.MainNotions.TestSideCounting
