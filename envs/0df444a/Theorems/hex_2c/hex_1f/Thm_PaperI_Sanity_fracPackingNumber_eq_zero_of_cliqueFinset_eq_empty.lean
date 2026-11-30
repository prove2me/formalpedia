-- Prove2me | Theorems.hex_2c.hex_1f.Thm_PaperI_Sanity_fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty
-- name    : PaperI.Sanity.fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T03:06:38.427328+00:00
-- url     : https://prove2.me/theorems/2c1fc26f-be29-49f6-ac03-3e64ceef1c75
-- title:
--   Sanity: frac Packing Number eq zero of clique Finset eq empty
-- statement:
--   A graph without triangles has `ν₃* = 0`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L33-L40
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridgeSanity.lean#L33-L40

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset

theorem PaperI.Sanity.fracPackingNumber_eq_zero_of_cliqueFinset_eq_empty {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.cliqueFinset 3 = ∅) :
    fracPackingNumber G = 0 := by sorry
