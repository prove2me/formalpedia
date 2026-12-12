-- Prove2me | Theorems.hex_0e.hex_09.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_strip_prime_factor
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.strip_prime_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:56.631845+00:00
-- url     : https://prove2.me/theorems/0e099bfd-2986-5155-a905-220b3c0cbedd
-- title:
--   Strip prime factor (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.strip_prime_factor` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2175-L2192

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.strip_prime_factor {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (hpk : p ∣ k) :
    ∃ e m, 1 ≤ e ∧ 1 ≤ m ∧ ¬(p ∣ m) ∧ k = p ^ e * m := by sorry
