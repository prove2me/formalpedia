-- Prove2me | solution 1 for PositivityTheory.ResPlug.FromRes.resK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:47:33.624465+00:00
-- url     : https://prove2.me/submissions/c66c888c-a210-4288-becd-45e1969d1e94

import Mathlib
import Definitions.hex_7f.hex_a0.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PlugResW
import Definitions.hex_fb.hex_af.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PlugPrincW
import Definitions.hex_17.hex_d6.Def_Development_WeilBound_CoreStatements_ResolutionCharZero_PlugResK
import Theorems.hex_b4.hex_09.Thm_PositivityTheory_ResPlug_FromRes_princW
import Theorems.hex_63.hex_ac.Thm_PositivityTheory_ResPlug_FromRes_resW
import Theorems.hex_2f.hex_32.Thm_PositivityTheory_ResPlug_resK_of_weak


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ResPlug PositivityTheory.ResPlug.FromRes
namespace PositivityTheory.ResPlug.FromRes
theorem _root_.solution : ReciprocityTheory.ChartRestriction.G.Geo.ResK.ResKStatement :=
  PositivityTheory.ResPlug.resK_of_weak resW princW
end PositivityTheory.ResPlug.FromRes
