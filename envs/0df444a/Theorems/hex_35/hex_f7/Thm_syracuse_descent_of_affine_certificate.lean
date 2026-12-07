-- Prove2me | Theorems.hex_35.hex_f7.Thm_syracuse_descent_of_affine_certificate
-- name    : syracuse_descent_of_affine_certificate
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-07T05:03:00.221615+00:00
-- url     : https://prove2.me/theorems/35f7ff98-25a8-5563-95f1-d72fbe5eea9f
-- title:
--   A uniform affine certificate modulo $2^K$ forces Syracuse descent
-- statement:
--   Let $T(n)$ be the odd part of $3n+1$ (the Syracuse map), and let $\mathrm{cert}(K,r)$ be the uniform affine descent certificate `syracuseAffineCertificate` for the residue class $r \bmod 2^K$. For all $K,n\in\mathbb N$,
--
--   $$
--   \mathrm{cert}\bigl(K,\; n \bmod 2^K\bigr)=\mathrm{true}\;\Longrightarrow\;\exists\, t\in\mathbb N:\; T^{t}(n)<n .
--   $$
--
--   This is the soundness of Terras' uniform stopping-time criterion, stated for every modulus $2^K$ at once. A finite computation on the residue $n \bmod 2^K$ certifies descent for every member of the class.
--
--   Its role is to sieve residual descent statements. Any open statement of the form "$n$ satisfies $H(n)$, hence some $T^t(n)<n$" reduces, by cases on the certificate, to this theorem together with the same statement under the extra hypothesis $\mathrm{cert}(K,\,n \bmod 2^K)=\mathrm{false}$. One hypothesis removes every residue class modulo $2^K$ with a uniform certificate, so no list of classes has to be written out.
-- source:
--   R. Terras, A stopping time problem on the positive integers, Acta Arith. 30 (1976) 241-252 (coefficient stopping time on residue classes mod 2^k); J. C. Lagarias, The 3x+1 problem and its generalizations, Amer. Math. Monthly 92 (1985) 3-23, https://websites.umich.edu/~lagarias/3x%2B1.html

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_ea.Def_syracuseAffineCertificate

theorem syracuse_descent_of_affine_certificate (K n : ℕ)
    (hcert : syracuseAffineCertificate K (n % 2 ^ K) = true) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by sorry
