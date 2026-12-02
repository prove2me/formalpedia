-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.stmtF_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:20:47.425732+00:00
-- url     : https://prove2.me/submissions/0ab580a3-ba35-43e0-93c8-e21b523cb30b

import Definitions.hex_f0.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LiftBoundOfIntegrality
import Definitions.hex_1d.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FormValuationGeNegDegree
import Definitions.hex_bf.hex_eb.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeValueEstimateOfRecordValue
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Definitions.hex_d3.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestrictedHeckeIntegralOfEdges
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
import Definitions.hex_ca.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HeckeConditionOfAdm
import Definitions.hex_8d.hex_23.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_SmulPsiGUp
import Definitions.hex_da.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PositivityConditionHolds
import Definitions.hex_d6.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CommonEigenvectorThird
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_FirstTheoremPlaceBound
import Definitions.hex_ab.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EbBrJet
import Definitions.hex_ee.hex_d4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PrvAndKernelCommutationUpToUnitsOfRests
import Theorems.hex_90.hex_91.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_stmt_proved

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime]
variable {X : Sys p}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : KudlaFamilyStatement Fm := fun x i => stmt_proved (Fm.D x i)
end Formalism.MainNotions.FormalGroupSystem.Pf
