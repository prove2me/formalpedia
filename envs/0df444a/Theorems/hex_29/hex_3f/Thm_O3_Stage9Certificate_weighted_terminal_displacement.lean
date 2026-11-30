-- Prove2me | Theorems.hex_29.hex_3f.Thm_O3_Stage9Certificate_weighted_terminal_displacement
-- name    : O3.Stage9Certificate.weighted_terminal_displacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:44:46.910443+00:00
-- url     : https://prove2.me/theorems/293f7311-c9f5-4473-b44c-edbd384252e8
-- title:
--   Stage9 Certificate: weighted terminal displacement
-- statement:
--   Discrete change-of-order identity behind the second pairing sum.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L147-L167
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Certificate.lean#L147-L167

import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
set_option autoImplicit true
open O3
open O3.Stage9Certificate

theorem O3.Stage9Certificate.weighted_terminal_displacement (n : ℕ) (w v : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, w i * (v n - v i)) =
      ∑ k ∈ Finset.range n,
        (∑ i ∈ Finset.range (k + 1), w i) * (v (k + 1) - v k) := by sorry
