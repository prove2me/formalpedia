-- Prove2me | Theorems.hex_0b.hex_50.Thm_Octonion_re_mul_conj_self
-- name    : Octonion.re_mul_conj_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:19.894949+00:00
-- url     : https://prove2.me/theorems/0b50fdfc-e83f-4fb1-ae3c-a99de2776762
-- title:
--   Octonion: re mul conj self
-- statement:
--   Positive-definiteness of the trace form: `⟨x, x⟩ = N(x)`.  This is `Octonion.mul_conj`
--   read at coordinate `0`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L89-L90
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L89-L90

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.re_mul_conj_self (x : Octonion) : re (mul x (conj x)) = norm_sq x := by sorry
