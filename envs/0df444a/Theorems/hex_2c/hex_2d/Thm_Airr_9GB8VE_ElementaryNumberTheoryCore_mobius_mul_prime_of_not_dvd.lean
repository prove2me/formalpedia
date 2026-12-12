-- Prove2me | Theorems.hex_2c.hex_2d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_mobius_mul_prime_of_not_dvd
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_of_not_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:49.976952+00:00
-- url     : https://prove2.me/theorems/2c2d2f6e-6a0b-5b94-9a1c-aa4591412f4b
-- title:
--   Mobius mul prime of not dvd (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_of_not_dvd` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L1918-L2014

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.mobius_mul_prime_of_not_dvd {p m : Nat} (hp : IsPrime p) (hm : 1 ≤ m) (hnd : ¬(p ∣ m)) :
    mobius (p * m) = -(mobius m) := by sorry
