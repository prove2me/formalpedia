-- Prove2me | Theorems.hex_03.hex_38.Thm_Octonion_re_conj
-- name    : Octonion.re_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:18:37.466584+00:00
-- url     : https://prove2.me/theorems/0338d20a-1ad4-41d6-8659-e1060511257d
-- title:
--   Octonion: re conj
-- statement:
--   Conjugation fixes the real part.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L77-L78
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L77-L78

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.re_conj (x : Octonion) : re (conj x) = re x := by sorry
