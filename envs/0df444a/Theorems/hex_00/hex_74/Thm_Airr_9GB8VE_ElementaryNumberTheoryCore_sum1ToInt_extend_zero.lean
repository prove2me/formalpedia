-- Prove2me | Theorems.hex_00.hex_74.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_extend_zero
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_extend_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:44.779016+00:00
-- url     : https://prove2.me/theorems/0074d896-eb5e-53f3-8947-58364cdae3b8
-- title:
--   Sum1 To Int extend zero (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_extend_zero` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2096-L2109

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_extend_zero {f : Nat → Int} {a b : Nat} (hab : a ≤ b)
    (hzero : ∀ k, a < k → k ≤ b → f k = 0) :
    sum1ToInt f b = sum1ToInt f a := by sorry
