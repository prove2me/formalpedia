-- Prove2me | Theorems.hex_1b.hex_9b.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_minPrimeFactorLoop_spec
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactorLoop_spec
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:40.648562+00:00
-- url     : https://prove2.me/theorems/1b9be290-86e2-536f-a0fb-92ebb7448af2
-- title:
--   Min Prime Factor Loop spec (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactorLoop_spec` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L1833-L1908

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.minPrimeFactorLoop_spec (n d fuel : Nat) (hd : 2 ≤ d) (hn : d ≤ n) (hfuel : n < d + fuel)
    (hno : ∀ k, 2 ≤ k → k < d → ¬(k ∣ n)) :
    let p := minPrimeFactorLoop n d fuel
    IsPrime p ∧ p ∣ n ∧ ∀ k, 2 ≤ k → k < p → ¬(k ∣ n) := by sorry
