-- Prove2me | Theorems.hex_45.hex_33.Thm_O3_Stage9Certificate_ogmg_endpoint_audit_n1
-- name    : O3.Stage9Certificate.ogmg_endpoint_audit_n1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:46:02.539951+00:00
-- url     : https://prove2.me/theorems/4533bda2-f20d-5d32-bcf0-21e7374ad93c
-- title:
--   Stage9 Certificate: ogmg endpoint audit n1
-- statement:
--   Exact source endpoint audit at `n=1`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L243-L249
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L243-L249

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.ogmg_endpoint_audit_n1 (g : ℕ → ℝ) :
    stage9Theta 1 1 = 1 ∧
      stage9Theta 1 0 ^ 2 - stage9Theta 1 0 =
        2 * stage9Theta 1 1 ^ 2 ∧
      auditP 1 g 2 = g 1 := by sorry
