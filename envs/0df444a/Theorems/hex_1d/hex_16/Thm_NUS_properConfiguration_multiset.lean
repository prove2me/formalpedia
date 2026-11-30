-- Prove2me | Theorems.hex_1d.hex_16.Thm_NUS_properConfiguration_multiset
-- name    : NUS.properConfiguration_multiset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:21:56.610625+00:00
-- url     : https://prove2.me/theorems/1d16365c-5461-4880-9240-6840d3bce0b1
-- title:
--   NUS: proper Configuration multiset
-- statement:
--   The NUS construction uses the proper Configuration multiset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1602-L1605
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L1602-L1605

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.properConfiguration_multiset {V : Type*} [DecidableEq V]
    (j : V) (ν : Multiset V) (hj : j ∉ ν) (hν : ν.card = 2) :
    (Sym2.equivMultiset V) (properConfiguration j ν hj hν).τ = ⟨ν, hν⟩ := by sorry
