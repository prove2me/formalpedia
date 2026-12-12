-- Prove2me | Theorems.hex_08.hex_c1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_swap
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:08.783649+00:00
-- url     : https://prove2.me/theorems/08c1f36f-be04-5bbc-b3b8-a7aa1d55e9c8
-- title:
--   Sum1 To Int swap (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_swap` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L230-L233

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_swap (f : Nat → Nat → Int) (m n : Nat) :
    sum1ToInt (fun i => sum1ToInt (fun j => f i j) n) m =
    sum1ToInt (fun j => sum1ToInt (fun i => f i j) m) n := by sorry
