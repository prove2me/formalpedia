-- Prove2me | Theorems.hex_44.hex_b0.Thm_APSCounting893_Main_laurent_monic_residue
-- name    : APSCounting893.Main.laurent_monic_residue
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:45:01.411989+00:00
-- url     : https://prove2.me/theorems/44b0cbf3-d77c-5305-a360-39458f74f4df
-- title:
--   Monic approximate relations give integral Laurent coordinates and residue roots
-- statement:
--   Let K be a field and D an extended Laurent valuation/residue model on the actual field $\Omega=\overline{K((t))}$. Let $\mathcal O_D$ be its valuation ring and $\rho_D:\mathcal O_D\to K$ its residue homomorphism. Let P be a monic polynomial of positive degree with coefficients in $\mathcal O_D$. For every $z\in\Omega$,
--   $$
--   v_D(P(z))>0
--   \quad\Longrightarrow\quad
--   z\in\mathcal O_D\ \text{ and }\
--   \overline P\bigl(\rho_D(z)\bigr)=0,
--   $$
--   where $\overline P$ is obtained by taking the residue of each coefficient. Membership in the valuation ring is retained by an explicit representative of z.
--
--   No characteristic, separability, or finite ramification condition is needed. In particular, exact monic relations imply the integrality and residue properties of the output coordinates in the APS line construction. The positive-error version also applies to approximate relations.
-- source:
--   Agarwal–Hari–Pandey–Shukla, Approximate Polynomial Satisfiability and Integral Closure Membership in the Counting Hierarchy, STOC 2027 submission #893, Lemma 4.4, printed p. 17, and Proposition 4.5, first direction and its monic-equation proof, printed p. 18; Remark 6.7, printed p. 27, actual Laurent algebraic closure and residue specialization in arbitrary characteristic. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is the valuation-ring monic-relation step in that proof, retaining the stronger positive-error form: subtracting the integral value P(z) gives an exact monic equation.

import Definitions.hex_29.hex_47.Def_APSCounting893_Main_LaurentValuationData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.laurent_monic_residue {K : Type} [Field K]
    (D : LaurentValuationData K) (p : Polynomial D.ring) (hp : p.Monic)
    (hDegree : 0<p.natDegree) (z : AlgebraicLaurentField K)
    (hEval : 0<D.valuation (Polynomial.eval₂ D.ring.subtype z p)) :
    ∃ w : D.ring,w.val=z ∧ Polynomial.eval₂ D.residue (D.residue w) p=0 := by sorry
