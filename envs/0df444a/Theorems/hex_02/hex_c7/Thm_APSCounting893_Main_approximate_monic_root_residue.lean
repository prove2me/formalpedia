-- Prove2me | Theorems.hex_02.hex_c7.Thm_APSCounting893_Main_approximate_monic_root_residue
-- name    : APSCounting893.Main.approximate_monic_root_residue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T15:20:56.04195+00:00
-- url     : https://prove2.me/theorems/02c71a28-0db7-55ca-9bf1-b95e99d0f6d3
-- title:
--   Residues of approximate monic roots are actual roots
-- statement:
--   Let $p\in\mathbb C[T]$ be monic of positive degree, and let $z\in\mathbb C((t^{\mathbb Q}))$ be a Hahn series. Write $v$ for its additive valuation, with $v(0)=+\infty$, and write $\operatorname{res}(z)$ for its coefficient at exponent zero. If
--   $$
--   v(p(z))>0,
--   $$
--   then
--   $$
--   v(z)\ge0,\qquad p(\operatorname{res}(z))=0.
--   $$
--   Thus an auxiliary algebraic coefficient approaching a monic defining equation remains integral and specializes to an actual root. This is a valuation-theoretic step for coefficient-field specialization in the APS proof. No finite ramification denominator is required for this assertion.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Theorem 3.11 and the residue specialization in Proposition 4.5, printed pp. 13 and 18; Remark 6.7, p. 27, coefficient-field and valuation extensions. The stated monic-root residue assertion is the elementary valuation-ring consequence used for that specialization. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf

import Definitions.hex_46.hex_5a.Def_APSCounting893_Main_Geometry
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.approximate_monic_root_residue (p : Polynomial ℂ) (hp : p.Monic)
    (hDegree : 0 < p.natDegree) (z : PuiseuxAmbient)
    (hEval : 0 < (Polynomial.eval₂ HahnSeries.C z p).orderTop) :
    0 ≤ z.orderTop ∧ p.eval (z.coeff 0)=0 := by sorry
