-- Prove2me | solution 3 for FirstPassageLinearTransport.timeoutLandingBad_eq_timeoutShellBad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:46:22.113225+00:00
-- url     : https://prove2.me/submissions/626c5547-491b-4c3e-bd16-e6e24ad80680

import Definitions.hex_5a.hex_1f.Def_FirstPassageLinearTransport_TimeoutTimeSupport
import Definitions.hex_55.hex_b4.Def_FirstPassageLinearTransport_TimeSupportTransport
import Definitions.hex_4d.hex_c6.Def_FirstPassageLinearTransport_TimeoutFirstBad
set_option autoImplicit true
open FirstPassageLinearTransport
noncomputable section
theorem solution
    (K₀ : ℝ) (L p : ℕ) :
    timeoutLandingBad K₀ L p = timeoutShellBad K₀ L (p - 1) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold timeoutLandingBad; try unfold timeoutShellBad; first | rfl | omega | ring | norm_num | simp_all | grind)
