-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.lc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:37:36.641822+00:00
-- url     : https://prove2.me/submissions/2eecd9e3-9a43-4273-a559-47e5a876efe4

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] (B : Base O)
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution : B.lc = ((B.ℓ : ℕ) : PowerSeries O) := by
  simp [Base.lc]
end Formalism.ExponentWindows.E.S1
