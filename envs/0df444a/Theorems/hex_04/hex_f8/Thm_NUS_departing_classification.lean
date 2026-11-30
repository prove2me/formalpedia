-- Prove2me | Theorems.hex_04.hex_f8.Thm_NUS_departing_classification
-- name    : NUS.departing_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:23:30.570035+00:00
-- url     : https://prove2.me/theorems/04f8322d-b532-4486-833e-71254510dc4c
-- title:
--   NUS: departing classification
-- statement:
--   The exhaustive direct/easy/proper classification following (4.1).
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L418-L429
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L418-L429

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.departing_classification {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hcard : ν.card ≤ 2) (hne : ν ≠ {i, j}) :
    IsUnitRelation (departingLive i j ν) ∨
      IsEasyDeparture i j ν ∨ IsProperDeparture i j ν := by sorry
