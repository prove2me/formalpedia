-- Prove2me | Theorems.hex_0c.hex_11.Thm_syracuse_survivor_descent_of_affine_certificate
-- name    : syracuse_survivor_descent_of_affine_certificate
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T05:03:01.089295+00:00
-- url     : https://prove2.me/theorems/0c11ccb2-d873-5e1a-bca7-3d98f9ec9a52
-- title:
--   A uniform affine certificate for $2^k q-1$ makes the end of its initial run descend below $2^k q-1$
-- statement:
--   Let $T(n)$ be the odd part of $3n+1$, write $\operatorname{oc}(m)$ for the odd part of $m$, and let $\mathrm{cert}(K,r)$ be the uniform affine descent certificate `syracuseAffineCertificate`. Let $k\ge1$ and $q\ge1$, and put
--
--   $$
--   n=2^{k}q-1,\qquad y=\operatorname{oc}\!\left(3^{k}q-1\right).
--   $$
--
--   Assume the run endpoint has not dropped below the start, that is $n\le y$. If $\mathrm{cert}\bigl(K,\; n \bmod 2^K\bigr)=\mathrm{true}$, then
--
--   $$
--   \exists\, t\in\mathbb N:\quad T^{t}(y)<n .
--   $$
--
--   The number $n$ begins with a run of $k-1$ odd-to-odd steps $T^{i}(n)=3^{i}2^{k-i}q-1\ge n$ for $i<k$, and its $k$-th iterate is exactly $y$. Under the survival assumption $n\le y$, any descent of $n$ must therefore happen after the run, at an iterate of $y$.
--
--   This is the form needed to sieve the survivor residuals of the mission, whose conclusion is stated for the run endpoint $y$ rather than for $n$.
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252 (coefficient stopping time on residue classes mod 2^k); J. C. Lagarias, The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985) 3-23, https://websites.umich.edu/~lagarias/3x%2B1.html

import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

open Nat

theorem syracuse_survivor_descent_of_affine_certificate (K k q : ℕ)
    (hk : 1 ≤ k) (hq : 0 < q)
    (hsurvives : 2 ^ k * q - 1 ≤ ordCompl[2] (3 ^ k * q - 1))
    (hcert : syracuseAffineCertificate K ((2 ^ k * q - 1) % 2 ^ K) = true) :
    ∃ t : ℕ, syracuseStep^[t] (ordCompl[2] (3 ^ k * q - 1)) < 2 ^ k * q - 1 := by sorry
