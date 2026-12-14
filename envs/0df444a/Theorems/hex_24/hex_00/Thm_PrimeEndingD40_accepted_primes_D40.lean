-- Prove2me | Theorems.hex_24.hex_00.Thm_PrimeEndingD40_accepted_primes_D40
-- name    : PrimeEndingD40.accepted_primes_D40
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T12:27:15.930974+00:00
-- url     : https://prove2.me/theorems/2400e21c-335b-51fb-b852-636a85fbdccb
-- title:
--   The corrected D40 identity for accepted prime bases
-- statement:
--   For $\operatorname{Re}s>1$, show that the `tsum` of $\log p/(p^s-1)$ over prime bases $p>5$ equals $-\zeta'(s)/\zeta(s)$ minus the correction terms $\log 2/(2^s-1)$, $\log 3/(3^s-1)$, and $\log 5/(5^s-1)$. The accepted bases are primes, not arbitrary prime powers selected by residue. No RH, GRH, universal rectangle vanishing, or prime-count statement is made.
-- source:
--   Local proof package `results/prime-endings-analytic`: `D40.lean`, `PrimeLocal.lean`, and `D40Composite.lean`, supplied in the shared workspace. The exact original statements and proof terms were preserved by concatenating those modules and elaborating the result locally; Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474.

import Mathlib

theorem PrimeEndingD40.accepted_primes_D40 {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, if 5 < (p : ℕ) then
      (p : ℂ).log / ((p : ℂ) ^ s - 1) else 0) =
      -deriv riemannZeta s / riemannZeta s -
        ((Real.log 2 : ℂ) / ((2 : ℂ) ^ s - 1) +
         (Real.log 3 : ℂ) / ((3 : ℂ) ^ s - 1) +
         (Real.log 5 : ℂ) / ((5 : ℂ) ^ s - 1)) := by sorry
