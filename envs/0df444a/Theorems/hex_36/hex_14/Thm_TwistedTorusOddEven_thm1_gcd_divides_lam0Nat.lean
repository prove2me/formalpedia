-- Prove2me | Theorems.hex_36.hex_14.Thm_TwistedTorusOddEven_thm1_gcd_divides_lam0Nat
-- name    : TwistedTorusOddEven.thm1_gcd_divides_lam0Nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:13:28.378705+00:00
-- url     : https://prove2.me/theorems/36145632-9a1c-535e-a301-a9e76884da1c
-- title:
--   Thm1 gcd divides lam0 Nat: Theorem 1c: Universal divisibility g = gcd(2p + 1, 2r - 2) | lam0(p, r) for all r >= 1
-- statement:
--   Theorem 1c: Universal divisibility g = gcd(2p + 1, 2r - 2) | lam0(p, r) for all r >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwistedTorusOddEven.thm1_gcd_divides_lam0Nat` from `src/lean/TwistedTorusOddEvenCore.lean` (`ARR-2026-6WA0H7QXH28DVBVN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Chebyshev-Pell Pseudodeterminant, Universal Column-Sum Smith Normal Form Reduction, and Gauss-Lemma Positive Inertia of Odd-Stride Even-Ring Twisted Tori ", AIRR.SCIENCE record ARR-2026-6WA0H7QXH28DVBVN, https://airr.science/papers/ARR-2026-6WA0H7QXH28DVBVN/ â€” src/lean/TwistedTorusOddEvenCore.lean#L118-L149

import Definitions.hex_cb.hex_e8.Def_TwistedTorusOddEvenCore_8DVBVN

open TwistedTorusOddEven

theorem TwistedTorusOddEven.thm1_gcd_divides_lam0Nat (p r : Nat) (hr : r ≥ 1) :
    let g := Nat.gcd (2 * p + 1) (2 * (r - 1))
    g ∣ lam0Nat p r := by sorry
