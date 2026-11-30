-- Prove2me | Theorems.hex_2c.hex_f5.Thm_APSCounting893_Main_common_denominator_aps
-- name    : APSCounting893.Main.common_denominator_aps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T11:15:10.776273+00:00
-- url     : https://prove2.me/theorems/2cf56e5d-2b71-5aee-b0b8-273944fe09b8
-- title:
--   Clearing a common denominator preserves approximate polynomial satisfiability
-- statement:
--   Let $K$ be an infinite field, let $F=(f_1,\ldots,f_m):K^n\to K^m$ be a polynomial map, and let $Q\in K[x_1,\ldots,x_n]$ be nonzero. Introduce one variable $u$ and consider
--   $$
--   G(u,x)=\bigl(uQ(x)-1,\ uQ(x)f_1(x),\ldots,uQ(x)f_m(x)\bigr).
--   $$
--   Then
--   $$
--   0\in\overline{G(K^{n+1})}^{\,\mathrm{Zar}}
--   \quad\Longleftrightarrow\quad
--   0\in\overline{F(K^n)}^{\,\mathrm{Zar}}.
--   $$
--   The closures use the actual pointwise vanishing ideals. In particular the statement applies over every algebraic closure of a supported coefficient field, without a characteristic restriction. If a division circuit represents $f_i=P_i/Q$, the transformed outputs are $uP_i$ and $uQ-1$, so this equivalence supplies the geometric correctness of clearing division gates without expanding the polynomials.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Remark 1.5 (Division Gates), printed p. 3; coefficient-field extension in Remarks 1.6 and 6.7, pp. 3 and 27. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.common_denominator_aps {K : Type} [Field K] [Infinite K]
    {n m : ℕ} (F : PolynomialMap K n m) (Q : Polynomials K n) (hQ : Q ≠ 0) :
    let G : PolynomialMap K (n+1) (m+1) :=
      Fin.cases (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ Q - 1)
        (fun i => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (Q * F i))
    (0 : Affine K (m+1)) ∈ imageClosure G ↔
      (0 : Affine K m) ∈ imageClosure F := by sorry
