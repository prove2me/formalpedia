-- Prove2me | Theorems.hex_25.hex_41.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_int_sq_nonneg
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:49:34.688789+00:00
-- url     : https://prove2.me/theorems/25418eeb-b19e-5eb1-9e8b-0f906356179c
-- title:
--   Int sq nonneg (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.int_sq_nonneg` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L45-L52

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
