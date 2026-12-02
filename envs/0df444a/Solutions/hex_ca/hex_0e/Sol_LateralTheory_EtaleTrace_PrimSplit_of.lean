-- Prove2me | solution 1 for LateralTheory.EtaleTrace.PrimSplit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:28:42.240302+00:00
-- url     : https://prove2.me/submissions/91944214-55f2-4f29-956a-4fae42c973e5

import Definitions.hex_20.hex_00.Def_Development_EtaleCohomology_EtaleTrace_TwZeroPfSplit
import Definitions.hex_d6.hex_18.Def_Development_EtaleCohomology_EtaleTrace_PrimSplitPf
import Theorems.hex_0e.hex_0d.Thm_LateralTheory_EtaleTrace_ps_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.EtaleTrace
namespace LateralTheory.EtaleTrace
theorem _root_.solution : PrimSplit := fun q _ A _ ζ ξ => ps_split ζ.2.1 ζ.2.2 ξ.2.2
end LateralTheory.EtaleTrace
