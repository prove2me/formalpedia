-- Prove2me | Theorems.hex_20.hex_0f.Thm_NUS_count_singleton_apply
-- name    : NUS.count_singleton_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:18:48.230564+00:00
-- url     : https://prove2.me/theorems/200fbfae-4dab-467c-b9bd-3bc714047e07
-- title:
--   NUS: count singleton apply
-- statement:
--   The NUS construction uses the count singleton apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L190-L194
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L190-L194

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.count_singleton_apply {V : Type*} [DecidableEq V] (a v : V) :
    (({a} : Multiset V).count v : ℤ) = (Pi.single a (1 : ℤ) : V → ℤ) v := by sorry
