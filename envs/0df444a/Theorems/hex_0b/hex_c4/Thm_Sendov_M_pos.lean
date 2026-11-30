-- Prove2me | Theorems.hex_0b.hex_c4.Thm_Sendov_M_pos
-- name    : Sendov.M_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T17:53:35.713818+00:00
-- url     : https://prove2.me/theorems/0bc40158-33ea-52d6-92c3-92329cc778e0
-- title:
--   Sendov: M pos
-- statement:
--   The Sendov construction uses the M pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Common/Basic.lean#L27-L30
-- source:
--   https://github.com/teorth/sendov/blob/1ddea92d89f951a0a7cbbffa6c267cf7e6640b1d/Sendov/Common/Basic.lean#L27-L30

import Definitions.hex_62.hex_06.Def_Sendov_Defs
import Definitions.hex_4f.hex_fb.Def_Sendov_Common_Basic
set_option autoImplicit false
open Sendov
variable {n : ℕ} {α t : ℝ}

theorem Sendov.M_pos (hn : 2 ≤ n) : 0 < M n := by sorry
