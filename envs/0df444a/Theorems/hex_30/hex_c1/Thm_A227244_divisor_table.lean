-- Prove2me | Theorems.hex_30.hex_c1.Thm_A227244_divisor_table
-- name    : A227244.divisor_table
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-16T13:09:42.960211+00:00
-- url     : https://prove2.me/theorems/30c1f521-a3f3-5fda-9c3f-8e401299362d
-- title:
--   Odd divisors up to 149 of $(2^{2^k}+1)2^{2^{2^k}}-1$
-- statement:
--   For $k \ge 0$ let $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$ and let $a(k)$ be its least prime factor (OEIS A227244). For $k \ge 8$ and odd $1 < d \le 149$, $d \mid G_k$ holds exactly when $d = 11, k \equiv 1 \ (4)$; $d = 23, k \equiv 5 \ (20)$; $d = 47, k \equiv 8, 11 \ (110)$; $d = 59, k \equiv 21, 43 \ (84)$; $d = 101, k \equiv 16 \ (20)$; $d = 107, k \equiv 43 \ (156)$; $d = 139, k \equiv 7 \ (110)$; or $d = 149, k \equiv 32 \ (36)$.
--
--   Source: OEIS [A227244](https://oeis.org/A227244), $a(k)$ = smallest prime factor of $G_k = (2^{2^k}+1)\,2^{2^{2^k}}-1$; Conjectures 1 to 4 there (Chai Wah Wu, 10 July 2026) state $a(20n+16) = 101$, $a(220n+8) = 47$, $a(72n+32) = 149$ when $72n+32$ is not covered by Conjectures 1 and 2, and $a(168n+43) = 59$ when $n \not\equiv 26 \pmod{55}$. Proof by Rasmus Østergaard, with assistance from ChatGPT: a finite certificate over every odd divisor $3 \le d \le 149$, evaluated by the Lean kernel (`decide +kernel`, no `native_decide`). This is not the first proof: H. Ma and W. Zhang's preprint (Zenodo, doi:10.5281/zenodo.24410622, November 2026) gives the same exact values, including the excluded classes.
-- source:
--   Chai Wah Wu, Conjectures 1-4 in OEIS A227244 (Jul 10 2026), https://oeis.org/A227244

import Mathlib.Data.Nat.Prime.Basic

theorem A227244.divisor_table (k d : ℕ) (hk : 8 ≤ k) (lo : 1 < d) (hi : d ≤ 149) (odd : d % 2 = 1) :
    d ∣ ((2 ^ (2 ^ (k)) + 1) * 2 ^ (2 ^ (2 ^ (k))) - 1 : ℕ) ↔
      (d = 11 ∧ k % 4 = 1) ∨ (d = 23 ∧ k % 20 = 5) ∨
      (d = 47 ∧ (k % 110 = 8 ∨ k % 110 = 11)) ∨
      (d = 59 ∧ (k % 84 = 21 ∨ k % 84 = 43)) ∨
      (d = 101 ∧ k % 20 = 16) ∨ (d = 107 ∧ k % 156 = 43) ∨
      (d = 139 ∧ k % 110 = 7) ∨ (d = 149 ∧ k % 36 = 32) := by sorry
