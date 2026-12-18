-- Prove2me | solution 1 for PositivityTheory.ResPlug.WeightsCompactStabilizer.principalisationCharZero_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:45:49.20569+00:00
-- url     : https://prove2.me/submissions/acd42841-7de1-49a4-a85e-78a405ec1860

import Mathlib
import Definitions.hex_28.hex_0b.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroOfBoundary
import Definitions.hex_13.hex_71.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_RqGbnd
import Definitions.hex_3e.hex_f5.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PrincipalisationCharZeroClosed
import Theorems.hex_04.hex_b9.Thm_PositivityTheory_ResPlug_GBnd_gBoundary
import Theorems.hex_11.hex_91.Thm_PositivityTheory_ResPlug_WeightsCompactStabilizer_principalisationCharZero_of_boundary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.WeightsCompactStabilizer
namespace PositivityTheory.ResPlug.WeightsCompactStabilizer
theorem _root_.solution : GlobalTheory.CompanionTheory.Hypotheses₂.PrincipalisationCharZero :=
  principalisationCharZero_of_boundary PositivityTheory.ResPlug.GBnd.gBoundary
end PositivityTheory.ResPlug.WeightsCompactStabilizer
