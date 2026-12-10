-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.locOpEx_of_locFact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T09:48:48.404381+00:00
-- url     : https://prove2.me/submissions/40bba2a1-6239-4c1b-9993-8affe446ab2d

import Definitions.hex_6c.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocFactPf
import Definitions.hex_f4.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_AwayIn
import Definitions.hex_06.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_EvXTemperate
import Definitions.hex_c4.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LNe
import Definitions.hex_d9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocOpTop
import Theorems.hex_c2.hex_be.Thm_PositivityTheory_Rg_Sw_Glob_awayIn
import Theorems.hex_53.hex_5c.Thm_PositivityTheory_Rg_Sw_Glob_lNe
import Theorems.hex_9b.hex_a8.Thm_PositivityTheory_Rg_Sw_Glob_locOpEx_of_fact
import Theorems.hex_5a.hex_c8.Thm_PositivityTheory_Rg_Sw_Glob_schFP


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
namespace PositivityTheory.Rg.Sw.Glob
theorem _root_.solution (hF : LocFact) : LocOpEx := locOpEx_of_fact hF awayIn schFP lNe
end PositivityTheory.Rg.Sw.Glob
