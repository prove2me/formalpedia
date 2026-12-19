-- Prove2me | Theorems.hex_47.hex_74.Thm_cert246Data_left_locations_checked
-- name    : cert246Data.left_locations_checked
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:58:44.351473+00:00
-- url     : https://prove2.me/theorems/477410f5-abc6-574c-a815-1e03c99b9cd8
-- title:
--   The sparse norm lookup index is consistent across all 138 groups and 272 targets
-- statement:
--   The sparse norm lookup index is consistent across all 138 groups and 272 targets. The checked predicate is CertLhsLocationBlockCorrect for each of the 18 indices in its range.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/LHS/Defs.lean and Sparse/LhsCommands.lean. Explicit finite cases replace generated declarations.

import Definitions.hex_60.hex_6c.Def_PG246_LeftSparse
import Mathlib.Tactic.IntervalCases
open PrimeGaps PrimeGaps.Gap246

theorem cert246Data.left_locations_checked (i : ℕ) (hi : i < 18) : CertLhsLocationBlockCorrect i := by sorry
