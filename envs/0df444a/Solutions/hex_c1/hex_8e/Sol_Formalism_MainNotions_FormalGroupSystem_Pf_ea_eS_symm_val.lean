-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.ea_eS_symm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:58:36.089506+00:00
-- url     : https://prove2.me/submissions/1ee1a4a5-4dac-4451-903d-fe7b333ae16c

import Definitions.hex_dd.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EaGeCOfNorm
import Definitions.hex_96.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GainOfCapacityLoss

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {n' ν : ℕ} [NeZero ν] (hn : n' = 2 * ν)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (x : ZMod (2 * ν)) : ((ea_eS hn).symm x).val = x.val := rfl
end Formalism.MainNotions.FormalGroupSystem.Pf
