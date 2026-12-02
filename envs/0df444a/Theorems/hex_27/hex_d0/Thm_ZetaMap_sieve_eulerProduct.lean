-- Prove2me | Theorems.hex_27.hex_d0.Thm_ZetaMap_sieve_eulerProduct
-- name    : ZetaMap.sieve_eulerProduct
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:41:12.407588+00:00
-- url     : https://prove2.me/theorems/27d03645-84ed-597c-85b7-91b858cb06dc
-- title:
--   The sieve as an Euler product
-- statement:
--   For $\operatorname{Re}s>1$: $\prod_{p\text{ prime},\,p\ne2,5}(1-p^{-s})^{-1}=\sum_{\gcd(n,10)=1}n^{-s}$ (the factors at $2$ and $5$ are replaced by $1$).
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `DirichletCharacter.LSeries_eulerProduct_tprod`

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem sieve_eulerProduct {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (if (p : ℕ) = 2 ∨ (p : ℕ) = 5 then 1 else (1 - (p : ℂ) ^ (-s))⁻¹) =
      LSeries (fun n => if n.Coprime 10 then 1 else 0) s := by sorry
end ZetaMap
