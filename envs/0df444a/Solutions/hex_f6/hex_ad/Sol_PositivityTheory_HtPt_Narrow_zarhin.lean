-- Prove2me | solution 1 for PositivityTheory.HtPt.Narrow.zarhin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:08.93778+00:00
-- url     : https://prove2.me/submissions/a841febd-3bd9-46bb-9223-3bf6721e10a4

import Definitions.hex_62.hex_cb.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ZarhinTrick_ZarhinStatementOfDualCubeQiR
import Definitions.hex_f7.hex_6f.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_CubeTheoremHolds
import Definitions.hex_28.hex_be.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ZarTop
import Theorems.hex_c5.hex_dc.Thm_GlobalTheory_SpreadingModels_cubeTheorem_holds
import Theorems.hex_29.hex_7b.Thm_PositivityTheory_PrwZar_zarhinStatement_of_dual_cube


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Narrow
namespace PositivityTheory.HtPt.Narrow
theorem _root_.solution (hD : GlobalTheory.Published.DualAbelianScheme) : GlobalTheory.CompanionTheory.Ar.GR.ZarhinStatement :=
  PositivityTheory.PrwZar.zarhinStatement_of_dual_cube hD GlobalTheory.SpreadingModels.cubeTheorem_holds
end PositivityTheory.HtPt.Narrow
