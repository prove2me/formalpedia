-- Prove2me | Theorems.hex_12.hex_d4.Thm_collatz_coalescence_of_affine_certificate
-- name    : collatz_coalescence_of_affine_certificate
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T05:03:00.138233+00:00
-- url     : https://prove2.me/theorems/12d44495-76d4-54c0-9de6-dc3b00e9facf
-- title:
--   A uniform affine certificate modulo $2^K$ forces coalescence with a smaller Collatz orbit
-- statement:
--   Let $C$ be the Collatz map ($C(n)=n/2$ for even $n$ and $C(n)=3n+1$ for odd $n$), let $T(n)$ be the odd part of $3n+1$, and let $\mathrm{cert}(K,r)$ be the uniform affine descent certificate `syracuseAffineCertificate`. For all $K,n\in\mathbb N$, if
--
--   $$
--   \mathrm{cert}\bigl(K,\; n \bmod 2^K\bigr)=\mathrm{true},
--   $$
--
--   then there are $k,a,b\in\mathbb N$ with
--
--   $$
--   0<k<n\qquad\text{and}\qquad C^{a}(n)=C^{b}(k).
--   $$
--
--   In words, the Collatz orbit of $n$ merges with the orbit of a smaller positive integer. The certificate requires $n$ to be odd, so the Syracuse descent $T^{t}(n)<n$ given by the certificate takes place inside the Collatz orbit of $n$, and $k=T^{t}(n)$ works.
--
--   This is the coalescence form of the certificate. It is the form needed to sieve the residual statements of the mission whose conclusion is $\exists\,k<n$ with merging orbits.
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252 (coefficient stopping time on residue classes mod 2^k); J. C. Lagarias, The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985) 3-23, https://websites.umich.edu/~lagarias/3x%2B1.html

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

theorem collatz_coalescence_of_affine_certificate (K n : ℕ)
    (hcert : syracuseAffineCertificate K (n % 2 ^ K) = true) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by sorry
