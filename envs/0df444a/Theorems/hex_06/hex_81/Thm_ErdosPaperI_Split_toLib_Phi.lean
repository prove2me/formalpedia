-- Prove2me | Theorems.hex_06.hex_81.Thm_ErdosPaperI_Split_toLib_Phi
-- name    : ErdosPaperI.Split.toLib_Phi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:46:35.030893+00:00
-- url     : https://prove2.me/theorems/068167a4-ee4e-4689-ad35-e405b5d60fba
-- title:
--   Split: to Lib Phi
-- statement:
--   Transfer of the deficit functional `Φ` along `Split.toLib`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L143-L146
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/Solution.lean#L143-L146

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

theorem ErdosPaperI.Split.toLib_Phi (G : Split) : G.toLib.Phi = G.Phi := by sorry
