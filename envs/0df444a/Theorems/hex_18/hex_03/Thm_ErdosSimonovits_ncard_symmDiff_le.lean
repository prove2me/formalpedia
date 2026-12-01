-- Prove2me | Theorems.hex_18.hex_03.Thm_ErdosSimonovits_ncard_symmDiff_le
-- name    : ErdosSimonovits.ncard_symmDiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T02:23:51.694229+00:00
-- url     : https://prove2.me/theorems/180304c8-95e7-54d2-b668-2d27417208a3
-- title:
--   Erdos Simonovits: ncard symm Diff le
-- statement:
--   Edit distance to `K` grows by at most the number of deleted edges when passing from a
--   subgraph `G'` to `G`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L74-L92
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/StabilityGeneral.lean#L74-L92

module
public import Mathlib
public import Definitions.hex_e1.hex_32.Def_StabilityLib_Furedi
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
public import Definitions.hex_f9.hex_d4.Def_StabilityLib_StabilityGeneral
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open ErdosSimonovits

theorem ErdosSimonovits.ncard_symmDiff_le {W : Type*} [Finite W] {G G' : SimpleGraph W} (h : G' ≤ G)
    (K : SimpleGraph W) :
    (symmDiff G K).edgeSet.ncard ≤
      (symmDiff G' K).edgeSet.ncard + (G.edgeSet.ncard - G'.edgeSet.ncard) := by sorry
