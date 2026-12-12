-- Prove2me | Theorems.hex_2e.hex_80.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_add
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:15.252531+00:00
-- url     : https://prove2.me/theorems/2e80c93e-caa0-53ff-816a-8fa2b90f75fc
-- title:
--   Sum1 To Int add (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_add` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L210-L212

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_add (f g : Nat → Int) (n : Nat) :
    sum1ToInt (fun k => f k + g k) n = sum1ToInt f n + sum1ToInt g n := by sorry
