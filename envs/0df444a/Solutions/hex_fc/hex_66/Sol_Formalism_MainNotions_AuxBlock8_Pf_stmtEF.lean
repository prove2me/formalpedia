-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.stmtEF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:08:33.025935+00:00
-- url     : https://prove2.me/submissions/2fb2b172-d46d-40a2-a6c5-b0aeaa1d4ec2

import Definitions.hex_fa.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_RemainingCountingStatement
import Definitions.hex_59.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_GainBoundAllAddOneOfGainBoundAllRequired
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_3b.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_LatticeChainSuccOfPartial
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Definitions.hex_b7.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarFam
import Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
import Theorems.hex_b3.hex_28.Thm_Formalism_MainNotions_AuxBlock8_Pf_rest0
import Theorems.hex_a2.hex_3f.Thm_Formalism_MainNotions_AuxBlock8_Pf_remainingCountingStatement_of_restStar
import Theorems.hex_86.hex_7a.Thm_Formalism_MainNotions_AuxBlock8_Pf_rest2
import Theorems.hex_8f.hex_88.Thm_Formalism_MainNotions_AuxBlock8_Pf_restW
import Theorems.hex_ff.hex_6b.Thm_Formalism_MainNotions_AuxBlock8_Pf_rest3
import Theorems.hex_03.hex_fa.Thm_Formalism_MainNotions_AuxBlock8_Pf_restT
import Theorems.hex_83.hex_2d.Thm_Formalism_MainNotions_AuxBlock8_Pf_restStar
import Theorems.hex_64.hex_b4.Thm_Formalism_MainNotions_AuxBlock8_Pf_stmtEF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : FamilyClosedForm Fm :=
  stmtEF_of Fm (rest0 Fm) (remainingCountingStatement_of_restStar Fm (restStar Fm)) (rest2 Fm) (restW Fm) (rest3 Fm) (restT Fm)
end Formalism.MainNotions.AuxBlock8.Pf
