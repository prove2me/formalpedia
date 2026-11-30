-- Prove2me | Theorems.hex_1c.hex_50.Thm_O3_controllerStep_done_queried
-- name    : O3.controllerStep_done_queried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:36.969049+00:00
-- url     : https://prove2.me/theorems/1c50cb14-7a6a-5a83-9e08-a322cfb686fe
-- title:
--   O3: controller Step done queried
-- statement:
--   A successful finish points to an actually queried terminal observation.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L340-L355
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L340-L355

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.controllerStep_done_queried
    {cfg : ControllerConfig} {state : ControllerState d}
    {report : TrialReport d} {finish : ControllerFinish d}
    (hvalid : TrialValid oracle gradientSize cfg.eps L R
      (state.scale cfg) (state.radius cfg) report)
    (hdone : controllerStep cfg state report = .done finish) :
    WasQueried report.observations finish.point ∧
      gradientSize (oracle.gradient finish.point) ≤ cfg.eps := by sorry
