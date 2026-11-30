-- Prove2me | Theorems.hex_0c.hex_7c.Thm_Octonion_re_hmul_comm
-- name    : Octonion.re_hmul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:28:16.749899+00:00
-- url     : https://prove2.me/theorems/0c7c9c6a-eed6-43a8-b180-f953678f1358
-- title:
--   Octonion: re hmul comm
-- statement:
--   `re_mul_comm` in `*` notation.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L70-L70
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L70-L70

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.re_hmul_comm (x y : Octonion) : re (x * y) = re (y * x) := by sorry
