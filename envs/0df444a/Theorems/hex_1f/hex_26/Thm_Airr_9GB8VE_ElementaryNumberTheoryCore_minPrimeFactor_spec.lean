-- Prove2me | Theorems.hex_1f.hex_26.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactor_spec
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactor_spec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:39.258747+00:00
-- url     : https://prove2.me/theorems/1f26035c-cf0b-5892-b8cf-bdce09a141a0
-- title:
--   Min Prime Factor spec (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactor_spec` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L1910-L1916

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactor_spec (n : Nat) (hn : 2 ≤ n) :
    IsPrime (minPrimeFactor n) ∧ minPrimeFactor n ∣ n ∧
    ∀ k, 2 ≤ k → k < minPrimeFactor n → ¬(k ∣ n) := by sorry
