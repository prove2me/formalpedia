-- Prove2me | Theorems.hex_32.hex_70.Thm_AHU_FFT_theorem_7_5
-- name    : AHU.FFT.theorem_7_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:53:42.53627+00:00
-- url     : https://prove2.me/theorems/32700518-f55e-5424-945f-a07da7873f78
-- title:
--   Theorem 7.5: modulo m = ω^{n/2} + 1, n is invertible and ω is a principal nth root of unity
-- statement:
--   Let $n$ and $\omega$ be positive powers of 2 and let $m=\omega^{n/2}+1$. Let $R_m$ be the ring of integers modulo $m$. Then in $R_m$, $n$ has a multiplicative inverse modulo $m$ and $\omega$ is a principal $n$th root of unity (in the three-condition sense of p. 252).
--
--   Differences from the source:
--   - encoding: n, ω positive powers of 2; R_m the integers modulo m → n ω : ℕ with n = 2^e, ω = 2^f for some e, f ≥ 1; R_m = ZMod (ω ^ (n / 2) + 1); reason: Lean convention; n/2 is exact because n is even
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 7.5, p. 266

import Mathlib
import Definitions.hex_17.hex_bd.Def_AHU_FFT_PrincipalRoot

namespace AHU.FFT

/-- **Theorem 7.5** (Aho–Hopcroft–Ullman 1974, p. 266). Let `n` and `ω` be positive powers of 2
and let `m = ω^{n/2} + 1`. Let `R_m` be the ring of integers modulo `m`. Then in `R_m`, `n` has a
multiplicative inverse modulo `m` and `ω` is a principal `n`th root of unity. -/
theorem theorem_7_5 (n ω : ℕ) (hn : ∃ e : ℕ, 1 ≤ e ∧ n = 2 ^ e) (hω : ∃ f : ℕ, 1 ≤ f ∧ ω = 2 ^ f) :
    IsUnit (n : ZMod (ω ^ (n / 2) + 1)) ∧
      IsPrincipalRoot (ω : ZMod (ω ^ (n / 2) + 1)) n := by sorry

end AHU.FFT
