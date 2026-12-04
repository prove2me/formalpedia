-- Prove2me | solution 1 for GlobalTheory.T.mass_ratio_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:33:16.228515+00:00
-- url     : https://prove2.me/submissions/f0fb7c11-5c55-4668-b1c5-269aaec79db1

import Mathlib
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioStatement
import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_61.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioStatementStatement
import Theorems.hex_6b.hex_3e.Thm_GlobalTheory_MassAtRecord_massRatio_at_record


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ D : D7, UnitaryVolumeMass.stMassRatio D := by
  first | exact @GlobalTheory.MassAtRecord.massRatio_at_record | exact GlobalTheory.MassAtRecord.massRatio_at_record | (intros; apply GlobalTheory.MassAtRecord.massRatio_at_record <;> assumption)
end _root_.GlobalTheory.T
