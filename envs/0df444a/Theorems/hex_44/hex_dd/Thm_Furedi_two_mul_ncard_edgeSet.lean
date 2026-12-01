-- Prove2me | Theorems.hex_44.hex_dd.Thm_Furedi_two_mul_ncard_edgeSet
-- name    : Furedi.two_mul_ncard_edgeSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:10.350346+00:00
-- url     : https://prove2.me/theorems/44dd1459-9fef-5006-9423-b6e0b4a547cf
-- title:
--   Furedi: two mul ncard edge Set
-- statement:
--   The Furedi construction uses the two mul ncard edge Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L162-L167
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Furedi.lean#L162-L167

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Furedi
variable {V : Type*} [Fintype V]

theorem Furedi.two_mul_ncard_edgeSet {W : Type*} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    2 * H.edgeSet.ncard = ∑ u, ∑ v, if H.Adj u v then 1 else 0 := by sorry
