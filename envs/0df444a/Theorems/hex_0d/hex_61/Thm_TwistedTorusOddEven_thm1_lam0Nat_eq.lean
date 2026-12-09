-- Prove2me | Theorems.hex_0d.hex_61.Thm_TwistedTorusOddEven_thm1_lam0Nat_eq
-- name    : TwistedTorusOddEven.thm1_lam0Nat_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:12:24.32712+00:00
-- url     : https://prove2.me/theorems/0d61930f-da6f-5f98-aa9d-5a9f2496b9f9
-- title:
--   Thm1 lam0 Nat eq: Helper cast from Nat to Int for lam0Nat when r >= 1
-- statement:
--   Helper cast from Nat to Int for lam0Nat when r >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusOddEven.thm1_lam0Nat_eq` from `src/lean/TwistedTorusOddEvenCore.lean` (`ARR-2026-6WA0H7QXH28DVBVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori ", AIRR.SCIENCE record ARR-2026-6WA0H7QXH28DVBVN, https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/ â€” src/lean/TwistedTorusOddEvenCore.lean#L105-L116

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem TwistedTorusOddEven.thm1_lam0Nat_eq (p r : Nat) (hr : r ≥ 1) :
    (lam0Nat p r : Int) = lam0 (p : Int) (r : Int) := by sorry
