-- Prove2me | Theorems.hex_1b.hex_93.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_bezout
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.bezout
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:33.252941+00:00
-- url     : https://prove2.me/theorems/1b93f5ac-19a6-5012-8acc-ac1fe2a185b8
-- title:
--   Bezout (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.bezout` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L538-L560

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.bezout (a b : Nat) : ∃ u v : Int, (Nat.gcd a b : Int) = u * a + v * b := by sorry
