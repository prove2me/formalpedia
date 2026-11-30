-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JS.finSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:06:52.927788+00:00
-- url     : https://prove2.me/submissions/70beb686-55ef-4628-9364-cf48c156cc67

import Definitions.hex_a9.hex_1c.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_WachTwistSplitTheoremHZero
import Definitions.hex_77.hex_dc.Def_Formalism_WachLatticeTwists_TorsionKernelSplitting_TorsionKernelProofs_TorsionLeHZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Classical
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JS
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JS
theorem _root_.solution : StatFinSub := by
  intro O _ _ _ Cs _ _ Fs hfin
  infer_instance
end Formalism.RepresentationBoundsCohomology.JS
