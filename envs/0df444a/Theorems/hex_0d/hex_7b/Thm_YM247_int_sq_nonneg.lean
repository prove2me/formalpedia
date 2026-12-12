-- Prove2me | Theorems.hex_0d.hex_7b.Thm_YM247_int_sq_nonneg
-- name    : YM247.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:18:53.834344+00:00
-- url     : https://prove2.me/theorems/0d7bd171-a90c-526b-8ed1-05d5856492e6
-- title:
--   Int sq nonneg: ! ### Part 3: Core Analytic Inequalities in Exact Integer Arithmetic
-- statement:
--   ! ### Part 3: Core Analytic Inequalities in Exact Integer Arithmetic
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.int_sq_nonneg` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L226-L231

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
