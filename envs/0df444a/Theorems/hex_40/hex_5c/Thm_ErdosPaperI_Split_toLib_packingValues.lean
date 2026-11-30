-- Prove2me | Theorems.hex_40.hex_5c.Thm_ErdosPaperI_Split_toLib_packingValues
-- name    : ErdosPaperI.Split.toLib_packingValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:50:38.299447+00:00
-- url     : https://prove2.me/theorems/405cc041-1511-444e-bc9a-8c6948556e87
-- title:
--   Split: to Lib packing Values
-- statement:
--   Transfer of the set of packing values along `Split.toLib`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L133-L137
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L133-L137

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
set_option autoImplicit true
@[expose] public section
public section
open ErdosPaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι

theorem ErdosPaperI.Split.toLib_packingValues (G : Split) : G.toLib.packingValues = G.packingValues := by sorry
