-- Prove2me | Theorems.hex_0e.hex_7e.Thm_PositivityTheory_CW_e2b
-- name    : PositivityTheory.CW.e2b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:54:30.373498+00:00
-- url     : https://prove2.me/theorems/0e7e962b-af2c-5697-8a93-893dc2247a59
-- title:
--   CW: e2b
-- statement:
--   The CW construction uses the e2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenOrthogonalForm.lean#L81-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/CasselmanWallach/EigenOrthogonalForm.lean#L81-L138

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_e4.hex_89.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CompactHaarRightInvariantInst
import Definitions.hex_f3.hex_75.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_EigenOrthogonalForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum MeasureTheory
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.CW
open BilinearFormCasimir

theorem PositivityTheory.CW.e2b : E2b := by sorry
