-- Prove2me | Theorems.hex_34.hex_30.Thm_HaoNing2026_fsx_prime_power_chars
-- name    : HaoNing2026.fsx_prime_power_chars
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:56:09.362215+00:00
-- url     : https://prove2.me/theorems/343011ba-1615-53f7-b3d2-067075e50785
-- title:
--   Prime-power case: characters with $D_kP_k\ne0$
-- statement:
--   If $|Z|=q^n$ for a prime $q$, $k<q$, $a_1,\dots,a_k$ are distinct and $b_1,\dots,b_k$ arbitrary, then there are characters $\chi_1,\dots,\chi_k$ of $Z$ with $\det(\chi_i(a_\ell))\cdot\operatorname{per}(\chi_i(b_\ell))\ne0$.
-- source:
--   Y. Hao and B. Ning, A proof of the Dasgupta-Karolyi-Serra-Szegedy conjecture, arXiv:2612.04436v1 (2026), Section 2, after (2.1), citing [4, proof of Theorem 1.6, Case 1, p. 434] with $H=Z$

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

namespace HaoNing2026

theorem fsx_prime_power_chars {Z : Type*} [AddCommGroup Z] [Fintype Z] (q n : ℕ) (hq : q.Prime)
    (hcard : Fintype.card Z = q ^ n) (k : ℕ) (hk : k < q) (a : Fin k → Z)
    (ha : Function.Injective a) (b : Fin k → Z) :
    ∃ χ : Fin k → AddChar Z ℂ, charDet χ a * charPerm χ b ≠ 0 := by sorry

end HaoNing2026
