-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.gam_lc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T21:12:42.955486+00:00
-- url     : https://prove2.me/submissions/16bdf65d-7cee-406f-ae2b-1518bf90dae0

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_d2.hex_a9.Thm_Formalism_ExponentWindows_E_S1_lc_eq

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
theorem _root_.solution (k : ℕ) : B.γ (B.lc ^ k) = B.lc ^ k := by
  rw [lc_eq]; simp
end Formalism.ExponentWindows.E.S1
