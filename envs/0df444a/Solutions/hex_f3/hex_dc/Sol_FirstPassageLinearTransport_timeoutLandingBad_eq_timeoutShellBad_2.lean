-- Prove2me | solution 2 for FirstPassageLinearTransport.timeoutLandingBad_eq_timeoutShellBad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:02:06.324618+00:00
-- url     : https://prove2.me/submissions/dddf06f4-5c0d-488c-983b-e56948c624e7

import Definitions.hex_5a.hex_1f.Def_FirstPassageLinearTransport_TimeoutTimeSupport
import Definitions.hex_55.hex_b4.Def_FirstPassageLinearTransport_TimeSupportTransport
import Definitions.hex_4d.hex_c6.Def_FirstPassageLinearTransport_TimeoutFirstBad
set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
theorem solution
    (K₀ : ℝ) (L p : ℕ) :
    timeoutLandingBad K₀ L p = timeoutShellBad K₀ L (p - 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
