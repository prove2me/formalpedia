-- Prove2me | Theorems.hex_05.hex_9f.Thm_interpolate_right
-- name    : interpolate_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T08:21:43.354313+00:00
-- url     : https://prove2.me/theorems/059fdedc-05b0-589e-b60b-df2220a743f4
-- title:
--   interpolate right: interpolate right
-- statement:
--   The interpolate right construction uses the interpolate right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L61-L63
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/interpolate.lean#L61-L63

import Definitions.hex_4d.hex_06.Def_Lean4_dipath
import Definitions.hex_81.hex_fb.Def_Lean4_dTop
import Definitions.hex_87.hex_84.Def_Lean4_interpolate
set_option autoImplicit true
open scoped unitInterval
universe u
variable (f g : C(I, I))

theorem interpolate_right : (interpolate f g).curry 1 = g := by sorry
