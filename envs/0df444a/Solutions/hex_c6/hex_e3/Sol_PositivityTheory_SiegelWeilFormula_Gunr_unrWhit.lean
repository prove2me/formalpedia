-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gunr.unrWhit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:41:26.869814+00:00
-- url     : https://prove2.me/submissions/7afe866c-2edf-4900-9520-b7f5492c4abb

import Definitions.hex_e8.hex_76.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CFinal
import Definitions.hex_2d.hex_f9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGood
import Definitions.hex_62.hex_9f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_Assemble
import Definitions.hex_30.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_UnrWhitOf
import Theorems.hex_2c.hex_10.Thm_PositivityTheory_SiegelWeilFormula_Gunr_almostGood
import Theorems.hex_e1.hex_8a.Thm_PositivityTheory_SiegelWeilFormula_Gunr_locC
import Theorems.hex_be.hex_a5.Thm_PositivityTheory_SiegelWeilFormula_Gunr_unrWhit_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
namespace PositivityTheory.SiegelWeilFormula.Gunr
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gen.UnrWhit := unrWhit_of_parts locC almostGood
end PositivityTheory.SiegelWeilFormula.Gunr
