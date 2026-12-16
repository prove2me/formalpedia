-- Prove2me | solution 1 for Formalism.MainNotions.TraceSpectra.stmtE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:46.649731+00:00
-- url     : https://prove2.me/submissions/ea1e0e64-4493-4073-a801-0a030fab115b

import Definitions.hex_ce.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_MemSupportedOf
import Definitions.hex_f3.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_ValGen
import Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Definitions.hex_2f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients
import Definitions.hex_bb.hex_39.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation
import Theorems.hex_a0.hex_58.Thm_Formalism_MainNotions_TraceSpectra_restChain
import Theorems.hex_46.hex_94.Thm_Formalism_MainNotions_PairMembershipBlocks_stmtE_of_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.TraceSpectra
namespace Formalism.MainNotions.TraceSpectra
theorem _root_.solution (D : Formalism.BasicNotions.D7) : tableLineDegreeFive.ClosedFormOfAdmitted D := Formalism.MainNotions.PairMembershipBlocks.stmtE_of_chain D restChain
end Formalism.MainNotions.TraceSpectra
