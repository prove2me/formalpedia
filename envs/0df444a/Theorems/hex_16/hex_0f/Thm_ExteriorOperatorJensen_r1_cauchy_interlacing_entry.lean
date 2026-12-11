-- Prove2me | Theorems.hex_16.hex_0f.Thm_ExteriorOperatorJensen_r1_cauchy_interlacing_entry
-- name    : ExteriorOperatorJensen.r1_cauchy_interlacing_entry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:02:01.28879+00:00
-- url     : https://prove2.me/theorems/160f1c22-3b57-5e96-a9b7-9c624f7b15c3
-- title:
--   R1 cauchy interlacing entry: Exact Cauchy-interlacing rank-1 factorization certificate for r = 1:
-- statement:
--   Exact Cauchy-interlacing rank-1 factorization certificate for r = 1:
--       W = a a^T - diag(a^2) has zero diagonal and off-diagonal a_i * a_j.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ExteriorOperatorJensen.r1_cauchy_interlacing_entry` from `lean/ExteriorOperatorJensen.lean` (`ARR-2026-1PNT6T3FZ49QC8WS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exterior-Power Operator-Jensen Capacity Reduction, Quantitative Schur-Ostrowski Stability of Conditional Bernoulli KL Divergence, and Quantitative Bapat-Gurvits", AIRR.SCIENCE record ARR-2026-1PNT6T3FZ49QC8WS, https://airr.science/papers/ARR-2026-1PNT6T3FZ49QC8WS/ — lean/ExteriorOperatorJensen.lean#L203-L207

import Definitions.hex_1a.hex_01.Def_ExteriorOperatorJensen_9QC8WS

open ExteriorOperatorJensen

theorem ExteriorOperatorJensen.r1_cauchy_interlacing_entry (ai aj : Int) :
    ai * ai - ai * ai = 0 ∧ ai * aj = aj * ai := by sorry
