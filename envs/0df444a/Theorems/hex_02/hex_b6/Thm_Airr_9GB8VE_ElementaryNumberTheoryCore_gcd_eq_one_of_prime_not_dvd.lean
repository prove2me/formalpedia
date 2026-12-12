-- Prove2me | Theorems.hex_02.hex_b6.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_gcd_eq_one_of_prime_not_dvd
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.gcd_eq_one_of_prime_not_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:17.758906+00:00
-- url     : https://prove2.me/theorems/02b61170-5a1f-5ac2-a299-c9aa4ba871cf
-- title:
--   Gcd eq one of prime not dvd (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.gcd_eq_one_of_prime_not_dvd` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L562-L569

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.gcd_eq_one_of_prime_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd p a = 1 := by sorry
