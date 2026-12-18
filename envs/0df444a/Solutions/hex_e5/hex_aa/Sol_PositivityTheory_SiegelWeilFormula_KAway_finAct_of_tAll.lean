-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KAway.finAct_of_tAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:04:04.748964+00:00
-- url     : https://prove2.me/submissions/c0fe4fa7-b3ab-4927-bc80-1d7012d71115

import Definitions.hex_ff.hex_e3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwayActOf
import Definitions.hex_ad.hex_71.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_FinTop
import Definitions.hex_1a.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_InFrameInvOf
import Definitions.hex_a3.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_WeylElementTransposeMul
import Definitions.hex_f9.hex_8e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_AwayActOfTAll
import Theorems.hex_81.hex_64.Thm_PositivityTheory_SiegelWeilFormula_KAway_adDecomp
import Theorems.hex_18.hex_42.Thm_PositivityTheory_SiegelWeilFormula_KAway_finAct_of
import Theorems.hex_69.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_kfour_auxEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
namespace PositivityTheory.SiegelWeilFormula.KAway
theorem _root_.solution (hT : PositivityTheory.SiegelWeilFormula.TAll) : PositivityTheory.SiegelWeilFormula.FinAct :=
  finAct_of hT PositivityTheory.SiegelWeilFormula.kfour.auxEx adDecomp
end PositivityTheory.SiegelWeilFormula.KAway
