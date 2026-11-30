-- Prove2me | Theorems.hex_33.hex_91.Thm_O3_exists_controllerCaps
-- name    : O3.exists_controllerCaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:23:39.645478+00:00
-- url     : https://prove2.me/theorems/339123ea-24a6-4b8b-99ee-042391c4949a
-- title:
--   O3: exists controller Caps
-- statement:
--   The two finite search caps follow from positivity; they are not supplied to the method.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L226-L266
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Controller.lean#L226-L266

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_fb.hex_11.Def_O3_Controller
set_option autoImplicit true
open O3

theorem O3.exists_controllerCaps (cfg : ControllerConfig) (L R : ℝ)
    (hM : 0 < cfg.initialScale) (hG : 0 < cfg.gradientSizeAtStart)
    (hR : 0 ≤ R) : Nonempty (ControllerCaps cfg L R) := by sorry
