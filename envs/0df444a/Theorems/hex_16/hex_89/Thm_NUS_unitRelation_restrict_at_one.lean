-- Prove2me | Theorems.hex_16.hex_89.Thm_NUS_unitRelation_restrict_at_one
-- name    : NUS.unitRelation_restrict_at_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:22:12.441823+00:00
-- url     : https://prove2.me/theorems/16892f0d-f5e6-517a-8ab7-7c3d5dd7c04c
-- title:
--   NUS: unit Relation restrict at one
-- statement:
--   Restricting coordinates after promotion preserves a unit relation incident with
--   an unpromoted positive endpoint.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L143-L165
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/Compression.lean#L143-L165

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
set_option autoImplicit false
open NUS
open MinimalNUS

theorem NUS.unitRelation_restrict_at_one {V : Type*} [Fintype V] [DecidableEq V]
    {w : V → ℤ} (i : V) (hu : IsUnitRelation w) (hi : w i = 1)
    (T : Finset V) (hiT : i ∉ T) :
    IsUnitRelation (fun v : {v : V // v ∉ T} => w v.1) := by sorry
