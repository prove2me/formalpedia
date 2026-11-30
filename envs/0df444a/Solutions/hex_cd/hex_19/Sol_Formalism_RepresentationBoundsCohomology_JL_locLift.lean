-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JL.locLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:53:48.18931+00:00
-- url     : https://prove2.me/submissions/0779774e-9eca-47e5-bcfd-8577907390d2

import Definitions.hex_5e.hex_64.Def_Formalism_WachLatticeTwists_SplitLocalLifts_Cocycles1MapOfEquivariant
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_93.hex_cc.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_RowCol
import Definitions.hex_3d.hex_86.Def_Formalism_WachLatticeTwists_SplitLocalLifts_SplitLocalLiftProofs_LocLift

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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JL
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR
namespace Formalism.RepresentationBoundsCohomology.JL
theorem _root_.solution : StatLocLift := by
  refine ⟨?_, ?_⟩ <;> intros <;> exact Iff.rfl
end Formalism.RepresentationBoundsCohomology.JL
