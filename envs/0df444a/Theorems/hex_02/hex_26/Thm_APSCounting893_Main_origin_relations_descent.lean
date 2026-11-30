-- Prove2me | Theorems.hex_02.hex_26.Thm_APSCounting893_Main_origin_relations_descent
-- name    : APSCounting893.Main.origin_relations_descent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T09:56:14.928196+00:00
-- url     : https://prove2.me/theorems/0226baef-4997-5c43-b210-755f027f956b
-- title:
--   APS relations descend to the coefficient field
-- statement:
--   Let $K$ be any field, let $E/K$ be an infinite field extension, and let $F=(f_1,\ldots,f_m)$ be polynomials over $K$ in $n$ variables. Regard $F_E$ as the same polynomial map over $E$. Then
--   $$
--   0\in\overline{F_E(E^n)}^{\,\mathrm{Zar}}
--   \iff
--   \bigl(P(F)=0\Longrightarrow P(0)=0\bigr)
--   \quad\text{for every }P\in K[y_1,\ldots,y_m].
--   $$
--   The base field $K$ need not be infinite, perfect or algebraically closed. Thus when $E$ is an algebraic closure, APS can be characterized entirely by the substitution kernel over the original coefficient field. In particular, the criterion is independent of the chosen infinite extension.
--
--   This gives the annihilator characterization used in Theorem 3.11 in a form suitable for the coefficient-field extensions of Remark 6.7. It does not equate geometric APS with image closure of the finite set $F(K^n)$ when $K$ is finite.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.11 (annihilator characterization) and Remark 6.7 (coefficient fields and algebraic closures), printed pp. 13–14 and 27, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. Generalized coefficient-descent form of the annihilator criterion.

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.origin_relations_descent {K E : Type}
    [Field K] [Field E] [Infinite E] [Algebra K E] {n m : ℕ}
    (F : PolynomialMap K n m) :
    (0 : Affine E m) ∈ imageClosure (fun i => MvPolynomial.map (algebraMap K E) (F i)) ↔
      ∀ p : Polynomials K m, MvPolynomial.eval₂Hom MvPolynomial.C F p=0 →
        MvPolynomial.eval (0 : Affine K m) p=0 := by sorry
