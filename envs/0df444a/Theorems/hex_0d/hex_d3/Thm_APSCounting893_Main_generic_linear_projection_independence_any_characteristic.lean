-- Prove2me | Theorems.hex_0d.hex_d3.Thm_APSCounting893_Main_generic_linear_projection_independence_any_characteristic
-- name    : APSCounting893.Main.generic_linear_projection_independence_any_characteristic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T10:45:01.821159+00:00
-- url     : https://prove2.me/theorems/0dd3743c-2ba2-569c-b89e-d0e0c518e59c
-- title:
--   Generic linear projections preserve algebraic independence in arbitrary characteristic
-- statement:
--   Let $K\subseteq E$ be fields of arbitrary characteristic. Let $f_1,\ldots,f_m\in E$, and suppose that a selected subfamily of $r$ of them is algebraically independent over $K$. For $k\ge r$, introduce independent matrix variables $A_{ij}$ and form
--   $$
--   \ell_i=\sum_{j=1}^m A_{ij}f_j\qquad(1\le i\le r).
--   $$
--   In the fraction field of $E[A]$, these $r$ generic linear combinations are algebraically independent over $K[A]$.
--
--   This is the generic independence step in the source's random output projection argument. It holds without a separability assumption, including when the chosen independent coordinates are inseparable powers. The statement is also valid for $r=0$.
-- source:
--   Derived algebraic step for Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Theorem 3.13 (printed p. 14), with the arbitrary-characteristic extension of Remark 6.7 (printed p. 27). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Basic
set_option autoImplicit false
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem APSCounting893.Main.generic_linear_projection_independence_any_characteristic
    {K E : Type} [Field K] [Field E] [Algebra K E] {m r k : ℕ}
    (hrk : r≤k) (f : Fin m → E) (g : Fin r → Fin m)
    (hg : AlgebraicIndependent K (f ∘ g)) :
    let S := MvPolynomial (Fin k × Fin m) E
    let T := FractionRing S
    AlgebraicIndependent (MvPolynomial (Fin k × Fin m) K)
      (fun i : Fin r => algebraMap S T (∑ j : Fin m, MvPolynomial.X (Fin.castLE hrk i,j)*MvPolynomial.C (f j))) := by sorry
