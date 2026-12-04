-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slopeMaxGiven_free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T03:08:18.607731+00:00
-- url     : https://prove2.me/submissions/757ef5d9-81fe-485d-895d-eed88a3b76e2

import Definitions.hex_db.hex_c0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ClassMapArchimedean
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_0e.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PStmtFree
import Theorems.hex_b7.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_class_map_archimedean
import Theorems.hex_ce.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_class_map_of_archimedean
import Theorems.hex_b5.hex_a3.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slopeMaxClass_of_map
import Theorems.hex_c4.hex_b5.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_slopeMaxGiven_of_class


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
theorem _root_.solution (D : D7) : SlopeMaxGiven D :=
  slopeMaxGiven_of_class D (slopeMaxClass_of_map D (class_map_of_archimedean D (class_map_archimedean D)))
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
