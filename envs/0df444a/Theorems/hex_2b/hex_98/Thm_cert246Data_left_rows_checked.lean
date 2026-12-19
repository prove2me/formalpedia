-- Prove2me | Theorems.hex_2b.hex_98.Thm_cert246Data_left_rows_checked
-- name    : cert246Data.left_rows_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:31.746111+00:00
-- url     : https://prove2.me/theorems/2b983d00-02fb-546c-b20d-d3ddd6804b7c
-- title:
--   All 138 signed norm rows and their queried supports pass the exact contraction checks
-- statement:
--   All 138 signed norm rows and their queried supports pass the exact contraction checks. The checked predicate is CertLhsRowCorrect for each of the 138 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/LHS/Defs.lean and Sparse/LhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.left_rows_checked (i : ℕ) (hi : i < 138) : CertLhsRowCorrect i := by sorry
