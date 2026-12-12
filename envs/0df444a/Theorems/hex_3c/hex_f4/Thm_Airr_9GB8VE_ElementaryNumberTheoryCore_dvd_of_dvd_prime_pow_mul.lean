-- Prove2me | Theorems.hex_3c.hex_f4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_of_dvd_prime_pow_mul
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_of_dvd_prime_pow_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:26.489661+00:00
-- url     : https://prove2.me/theorems/3cf4d48c-2278-5f11-86c2-5c0e769e2930
-- title:
--   Dvd of dvd prime pow mul (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_of_dvd_prime_pow_mul` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2150-L2173

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_of_dvd_prime_pow_mul {p e m d : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ d))
    (hdvd : d ∣ p ^ e * m) : d ∣ m := by sorry
