-- Prove2me | solution 1 for PositivityTheory.Lit1.ClozelPurity.clozelPurity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T13:48:42.850061+00:00
-- url     : https://prove2.me/submissions/4a45062b-bb4d-4f97-95d5-9be9c4807570

import Definitions.hex_dc.hex_35.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ClozelPurity_ClozelPurityOfBounded
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_5a.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_ClozelPurity_Bridge
import Theorems.hex_72.hex_54.Thm_GlobalTheory_CompanionTheory_CuspFinGL_cuspFormsBoundedGL
import Theorems.hex_ba.hex_08.Thm_PositivityTheory_S2_Clozel_clozelPurity_of_bounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Lit1 PositivityTheory.Lit1.ClozelPurity
namespace PositivityTheory.Lit1.ClozelPurity
theorem _root_.solution : GlobalTheory.Published.ClozelPurity :=
  PositivityTheory.S2.Clozel.clozelPurity_of_bounded GlobalTheory.CompanionTheory.CuspFinGL.cuspFormsBoundedGL
end PositivityTheory.Lit1.ClozelPurity
