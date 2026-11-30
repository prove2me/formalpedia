-- Prove2me | solution 1 for PositivityTheory.Stage1.PM.schurOrthogonalitySquareIntegrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:49:51.319849+00:00
-- url     : https://prove2.me/submissions/c5b30f30-32d4-4342-ac80-544397856fee

import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsOrthonormalOfUnimodular
import Definitions.hex_ba.hex_97.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RadfordShufflePolynomialHolds
import Definitions.hex_19.hex_15.Def_Development_WeilBound_CoreStatements_StandardPublishedResults_StandardTheoremStatements_SchurOrthogonalitySquareIntegrable
import Theorems.hex_8d.hex_9d.Thm_P2M_GlobalTheory_Published_schurOrthogonalitySquareIntegrable__5cb5e0c09d7a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Stage1 PositivityTheory.Stage1.PM
namespace PositivityTheory.Stage1.PM
theorem _root_.solution : GlobalTheory.Published.SchurOrthogonalitySquareIntegrable :=
  GlobalTheory.Published.schurOrthogonalitySquareIntegrable'
end PositivityTheory.Stage1.PM
