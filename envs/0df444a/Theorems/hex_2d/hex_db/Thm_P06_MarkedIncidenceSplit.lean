-- Prove2me | Theorems.hex_2d.hex_db.Thm_P06_MarkedIncidenceSplit
-- name    : P06_MarkedIncidenceSplit
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T20:20:44.661519+00:00
-- url     : https://prove2.me/theorems/2ddbf063-c9a7-506e-9620-15a987247ff9
-- title:
--   A marked-balanced incidence bag gives an exact CNF split
-- statement:
--   For any finite CNF given by signed literal lists, a finite tree decomposition D of its incidence graph, and any set A of variable or clause vertices, there is a bag S and a partition of all incidence vertices into L, S, R with no edge from L to R. Both 3|L ∩ A| and 3|R ∩ A| are at most 2|A|. The induced variable and clause side maps satisfy ValidSides. The combined number of separator variables and separator clauses is at most |S|, and |S| ≤ D.width + 1. For every pair of left and right variable assignments, splitCNFSat for the projected clauses holds if and only if some satisfying assignment of the original CNF restricts to those assignments.
-- source:
--   Apply the marked tree separator to the actual occurrence graph and derive the side conditions of the signed-list incidence split semantics theorem.

import Definitions.hex_48.hex_3d.Def_P06_MarkedIncidenceModel

theorem P06_MarkedIncidenceSplit : MarkedIncidence.Statement := by sorry
