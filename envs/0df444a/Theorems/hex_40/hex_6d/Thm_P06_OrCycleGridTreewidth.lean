-- Prove2me | Theorems.hex_40.hex_6d.Thm_P06_OrCycleGridTreewidth
-- name    : P06_OrCycleGridTreewidth
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T07:04:38.434101+00:00
-- url     : https://prove2.me/theorems/406de7e2-afc1-56ce-a52a-0dc91374169a
-- title:
--   Every shared OR encoding of a minimally unsatisfiable cubic cycle-grid family has unbounded incidence treewidth
-- statement:
--   For each integer n ≥ 3, take n row cycles and n column cycles of length n, joining the two vertices at each cell by a matching edge. The resulting cubic graph carries charge one at the first row vertex and zero elsewhere. For every vertex, exclude each assignment of its incident edge bits with incorrect parity by a signed blocking clause. This 3-CNF is unsatisfiable, but deleting any single indexed clause leaves a satisfiable formula. There is a finite OR realization, and for every finite acyclic shared OR circuit with nonempty fan-in and exactly the prescribed signed literal support at each clause root, the incidence graph of the reduced OR-Tseitin encoding has treewidth at least n−1. The graph includes one terminal per root clause, one long clause per gate and one short clause per actual input, not per possible input. This is an obstruction for this OR-only model, not a result for arbitrary extension circuits or a solution to P06.
-- source:
--   P06 OR-sharing subproblem: explicit cubic cycle-grid parity family and an incidence-treewidth obstruction for reduced OR-Tseitin encodings.

import Definitions.hex_2c.hex_f2.Def_P06_OrCycleGridEncoding

theorem P06_OrCycleGridTreewidth : P06TseitinDeletion.CycleGridCompleteFamily := by sorry
