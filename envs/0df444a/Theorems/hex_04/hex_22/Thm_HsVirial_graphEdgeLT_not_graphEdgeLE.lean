-- Prove2me | Theorems.hex_04.hex_22.Thm_HsVirial_graphEdgeLT_not_graphEdgeLE
-- name    : HsVirial.graphEdgeLT_not_graphEdgeLE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:52.906415+00:00
-- url     : https://prove2.me/theorems/0422aede-4162-5ea8-ac42-702954ab8317
-- title:
--   Hs Virial: graph Edge LT not graph Edge LE
-- statement:
--   The Hs Virial construction uses the graph Edge LT not graph Edge LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L117-L119
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L117-L119

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V] [DecidableEq V]

theorem HsVirial.graphEdgeLT_not_graphEdgeLE {a b : Sym2 V} (h : graphEdgeLT a b) :
    ¬graphEdgeLE b a := by sorry
