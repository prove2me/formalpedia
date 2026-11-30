-- Prove2me | Theorems.hex_08.hex_bf.Thm_HsVirial_graphicMatroid_isBase_iff_reachable_eq
-- name    : HsVirial.graphicMatroid_isBase_iff_reachable_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:08.755663+00:00
-- url     : https://prove2.me/theorems/08bf0cff-82f8-5990-9c19-d8d04a0c29ea
-- title:
--   Hs Virial: graphic Matroid is Base iff reachable eq
-- statement:
--   The Hs Virial construction uses the graphic Matroid is Base iff reachable eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L364-L438
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/GraphicMatroid.lean#L364-L438

import Definitions.hex_31.hex_4c.Def_NBCGraph
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_05.hex_6e.Def_GraphicMatroid
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable section

theorem HsVirial.graphicMatroid_isBase_iff_reachable_eq
    {G : SimpleGraph V} {B : Finset (Sym2 V)}
    (hB : IsGraphForest G B) :
    (graphicMatroid G).IsBase (B : Set (Sym2 V)) ↔
      (SimpleGraph.fromEdgeSet (B : Set (Sym2 V))).Reachable = G.Reachable := by sorry
