-- Prove2me | Theorems.hex_45.hex_ea.Thm_APSCounting893_Main_geometric_division_correction
-- name    : APSCounting893.Main.geometric_division_correction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T19:21:59.90463+00:00
-- url     : https://prove2.me/theorems/45ead0ca-bb85-5c56-935b-b27930708a12
-- title:
--   Exact integer division from the finite geometric reciprocal and one correction
-- statement:
--   Let N, D, B and M be natural numbers with $D>0$, $D\le B\le2D$, and $N<2^M$. Define
--   $$
--   S=\sum_{i=0}^{M-1}(B-D)^iB^{M-1-i},\qquad q=\left\lfloor\frac{NS}{B^M}\right\rfloor.
--   $$
--   Then exact integer division is recovered by one correction:
--   $$
--   \left\lfloor\frac ND\right\rfloor=
--   \begin{cases}
--   q+1,&(q+1)D\le N,\\
--   q,&(q+1)D>N.
--   \end{cases}
--   $$
--   This is the finite geometric-series division reduction. When B is a power of two, computing q only discards low binary digits of NS. The formula supplies the exact arithmetic step required to extract integer coefficients from unreduced rational representations in the finite-field resultant algorithm.
-- source:
--   Hesse–Allender–Mix Barrington, Uniform constant-depth threshold circuits for division and iterated multiplication, Journal of Computer and System Sciences 65 (2002), 695–716, §3, preprint p. 7, finite geometric-series reciprocal approximation and multiplication/comparison correction. https://people.cs.rutgers.edu/~allender/papers/division.pdf. Used by Andrews–Garg–Schost, Hilbert’s Nullstellensatz is in the Counting Hierarchy, arXiv:2602.17904, Theorem 2.12(3) and Theorem 6.7, printed pp. 48–49 (PDF pp. 51–52), integer division of an unreduced rational representation before finite-characteristic reduction. https://arxiv.org/pdf/2602.17904.

import Mathlib.Algebra.Ring.GeomSum
set_option autoImplicit false
namespace APSCounting893.Main
end APSCounting893.Main

theorem APSCounting893.Main.geometric_division_correction (N D B M : ℕ)
    (hD : 0<D) (hDB : D≤B) (hBD : B≤2*D) (hN : N<2^M) :
    let S := ∑ i∈Finset.range M,(B-D)^i*B^(M-1-i)
    let q := N*S/B^M
    (if (q+1)*D≤N then q+1 else q)=N/D := by sorry
