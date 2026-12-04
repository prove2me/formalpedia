-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_inequality_constant_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:36:40.678594+00:00
-- url     : https://prove2.me/submissions/ae83db80-0b2e-49ba-b80b-75f2542fb5c9

import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Theorems.hex_df.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slopeMaxGiven_free
import Theorems.hex_02.hex_06.Thm_Formalism_MainNotions_flipTwoThree_hookBound_holds
import Theorems.hex_9f.hex_72.Thm_Formalism_MainNotions_flipTwoThree_slope_bound_of_max_slope


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : SlopeMaxOpenPart D 4 :=
  slope_bound_of_max_slope hookBound_holds D (slopeMaxGiven_free D)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
