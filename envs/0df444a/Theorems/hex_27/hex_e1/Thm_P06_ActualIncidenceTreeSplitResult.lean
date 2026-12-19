-- Prove2me | Theorems.hex_27.hex_e1.Thm_P06_ActualIncidenceTreeSplitResult
-- name    : P06_ActualIncidenceTreeSplitResult
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T17:43:30.396468+00:00
-- url     : https://prove2.me/theorems/27e1aae9-86fc-5f8e-8eda-567e408578cc
-- title:
--   Actual incidence splits from finite tree decompositions
-- statement:
--   For any finite CNF represented by its signed literal-occurrence lists and any finite tree decomposition of the actual bipartite incidence graph (variable and clause IDs are disjoint sum constructors, with edges exactly at occurrences), the separator theorem produces a bag S and a disjoint left/right partition of every incidence vertex. The sides are balanced against the total number of incidence vertices (all variable and clause vertices), not against selected output endpoints. Assigning each variable and clause vertex the side of its graph part gives ValidSides without assuming it; separator clauses may touch variables on both outside sides. The resulting projected split-CNF is equivalent to satisfiability of the original formula with the specified left and right restrictions. The bag is exactly D.bags root, has size at most D.width+1, and the number of separator variables plus separator clauses is at most D.width+1.
-- source:
--   Composition of the public actual-incidence semantic model with the public finite-graph tree-decomposition separator source; no pair-width lower-bound claim is made.

import Definitions.hex_ce.hex_3a.Def_P06_ActualIncidenceTreeSplit

theorem P06_ActualIncidenceTreeSplitResult {V C T : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Fintype T] [DecidableEq T] (clauses : C → List (V × Bool)) (D : TreewidthEncoding.FiniteTreeDecomposition (TreewidthEncoding.ActualIncidenceSplit.occurrenceGraph clauses) T) : TreewidthEncoding.ActualIncidenceSplit.TreeDecompositionIncidenceSplitStatement clauses D := by sorry
