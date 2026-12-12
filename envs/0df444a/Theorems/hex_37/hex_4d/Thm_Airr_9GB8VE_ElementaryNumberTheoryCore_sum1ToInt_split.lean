-- Prove2me | Theorems.hex_37.hex_4d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_split
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:51.878888+00:00
-- url     : https://prove2.me/theorems/374dc5be-ec7f-50c5-96a2-7481fcfd6a9a
-- title:
--   Sum1 To Int split (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_split` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2085-L2094

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_split (f : Nat → Int) (a b : Nat) :
    sum1ToInt f (a + b) = sum1ToInt f a + sumRangeInt (fun k => f (a + k + 1)) b := by sorry
