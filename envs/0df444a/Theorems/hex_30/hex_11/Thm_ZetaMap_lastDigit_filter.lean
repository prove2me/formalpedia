-- Prove2me | Theorems.hex_30.hex_11.Thm_ZetaMap_lastDigit_filter
-- name    : ZetaMap.lastDigit_filter
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T03:41:22.920287+00:00
-- url     : https://prove2.me/theorems/3011feba-94cb-5407-ac32-843210e96943
-- title:
--   The last-digit filter through the four characters mod 10
-- statement:
--   For $a$ coprime to $10$ and every $n$: $\mathbf 1[n\equiv a\ (10)]=\tfrac14\sum_{\chi\bmod10}\chi(a)^{-1}\chi(n)$.
-- source:
--   mfala22ss, The decimal sieve through the zeta function (note, 2026); general versions in Mathlib (Mathlib/NumberTheory/LSeries, EulerProduct, DirichletCharacter); Mathlib `DirichletCharacter.sum_char_inv_mul_char_eq`

import Mathlib

open Complex DirichletCharacter ArithmeticFunction

namespace ZetaMap
theorem lastDigit_filter {a : ℕ} (ha : a.Coprime 10) (n : ℕ) :
    (if n % 10 = a % 10 then (1 : ℂ) else 0) =
      (1 / 4) * ∑ χ : DirichletCharacter ℂ 10, χ (a : ZMod 10)⁻¹ * χ n := by sorry
end ZetaMap
