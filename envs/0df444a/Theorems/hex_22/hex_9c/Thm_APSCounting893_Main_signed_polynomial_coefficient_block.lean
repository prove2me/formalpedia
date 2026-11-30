-- Prove2me | Theorems.hex_22.hex_9c.Thm_APSCounting893_Main_signed_polynomial_coefficient_block
-- name    : APSCounting893.Main.signed_polynomial_coefficient_block
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:16:31.060559+00:00
-- url     : https://prove2.me/theorems/229c85f0-d032-5306-a85f-1ae21a199a1d
-- title:
--   Signed coefficients from one block of an offset polynomial evaluation
-- statement:
--   Let $p\in\mathbb Z[Z]$ have degree less than $N$, let $B$ be a positive integer, and choose an integer offset $H\ge0$ such that every coefficient $c_i$ for $0\le i<N$ satisfies $0\le c_i+H<B$. Define the packed integer
--   $$W=p(B)+H\sum_{i=0}^{N-1}B^i.$$
--   Then $W$ is nonnegative and, for every $0\le q<N$,
--   $$c_q=\left(\left\lfloor\frac{W}{B^q}\right\rfloor\bmod B\right)-H.$$
--   This is an explicit signed-coefficient packing identity for the Kronecker reduction in the source. Taking $B$ to be a power of two lets a queried coefficient be recovered from a single binary block, without sequentially unpacking earlier coefficients.
-- source:
--   Derived coefficient-packing identity for Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Section 3.4, PDF/printed p. 15, Kronecker substitution reduction of coefficient-bit access to BitSLP; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. The offset makes the signed coefficients into ordinary bounded radix digits.

import Mathlib
set_option autoImplicit false

theorem APSCounting893.Main.signed_polynomial_coefficient_block
    (p : Polynomial ℤ) (B H N : ℕ) (hB : 0<B) (hN : p.natDegree<N)
    (hLower : ∀ i < N,-(H : ℤ)≤p.coeff i)
    (hUpper : ∀ i < N,p.coeff i+(H : ℤ)<(B : ℤ)) (q : ℕ) (hq : q<N) :
    let W : ℤ := p.eval (B : ℤ)+(H : ℤ)*∑ i ∈ Finset.range N,(B : ℤ)^i
    ((W.toNat/B^q%B : ℕ) : ℤ)-(H : ℤ)=p.coeff q := by sorry
