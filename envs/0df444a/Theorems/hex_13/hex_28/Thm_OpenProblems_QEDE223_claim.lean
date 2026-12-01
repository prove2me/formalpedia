-- Prove2me | Theorems.hex_13.hex_28.Thm_OpenProblems_QEDE223_claim
-- name    : OpenProblems.QEDE223.claim
-- status  : Proved
-- author  : @floration
-- created : 2026-11-28T08:51:14.09205+00:00
-- url     : https://prove2.me/theorems/1328e118-fbd1-424e-9e6c-c97251683d62
-- title:
--   Sudoku resolution bounds
-- statement:
--   For n ≥ 2 and a partial assignment A of symbols [n²] to cells of the n²×n² grid, let SUD_n(A) be the CNF in variables x_{c,v} (cell c holds v) consisting of: unit clauses for A; for every cell c, ⋁_v x_{c,v} and ¬x_{c,v} ∨ ¬x_{c,w} (v ≠ w); for every row, column and n×n box U, every v and distinct c,c' ∈ U, ¬x_{c,v} ∨ ¬x_{c',v}; and for every U and v, ⋁_{c∈U} x_{c,v}. Give a family (A_n), computable from n (in unary) in polynomial time, and ε > 0 such that for all sufficiently large n, SUD_n(A_n) is unsatisfiable and every resolution refutation of SUD_n(A_n) has at least 2^{n^ε} clauses.
-- source:
--   QED open problem QED-E223, https://floration.github.io/QED/#QED-E223

import Mathlib
import Definitions.hex_06.hex_19.Def_QED_E223

namespace OpenProblems.QEDE223
theorem claim : Claim := by sorry
end OpenProblems.QEDE223
