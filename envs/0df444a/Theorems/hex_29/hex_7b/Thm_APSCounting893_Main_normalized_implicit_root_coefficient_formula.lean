-- Prove2me | Theorems.hex_29.hex_7b.Thm_APSCounting893_Main_normalized_implicit_root_coefficient_formula
-- name    : APSCounting893.Main.normalized_implicit_root_coefficient_formula
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T21:12:14.747779+00:00
-- url     : https://prove2.me/theorems/297bfc3a-9bfd-5301-9a76-b058a06d7c6b
-- title:
--   Explicit normalized implicit-root coefficient formula (AGS Lemma 5.9)
-- statement:
--   Let $R$ be a commutative $\mathbb Q$-algebra, and let $H=(H_1,\ldots,H_n)$ be polynomials in $R[t,X_1,\ldots,X_n]$. Assume
--   $$H(0,0)=0,\qquad \left(\frac{\partial H_i}{\partial X_j}(0,0)\right)_{i,j}=I_n.$$
--   Let $\rho(t)\in R[[t]]^n$ be an actual common root, with every coordinate having zero constant term. Write the actual Jacobian determinant in the $X$ coordinates as
--   $$\Delta(t,X)=\det\left(\frac{\partial H_i}{\partial X_j}(t,X)\right)_{i,j}.$$
--   For every coordinate $i$ and every $N\ge0$,
--   $$[t^N]\rho_i(t)=\sum_{\substack{b\in\mathbb N^n\\ |b|\le2N}}(-1)^{|b|}[t^NX^b]\left(X_i\prod_{j=1}^n(H_j(t,X)-X_j)^{b_j}\Delta(t,X)\right).$$
--   The formula includes degree zero and uses no degree bound on the input polynomials. In the formal statement, the finite sum is indexed by the box $0\le b_j\le2N$, with an explicit test for the displayed total-exponent bound. The first finite coordinate is the parameter $t$, and the remaining coordinates are $X_1,\ldots,X_n$.
--
--   This is the complete explicit coefficient identity quoted in AGS Lemma 5.9. It expresses a normalized formal root through finite polynomial coefficient extraction, supplying the algebraic identity needed by the constant-depth resultant construction.
-- source:
--   Andrews–Garg–Schost, arXiv:2602.17904, Definition 5.8 and Lemma 5.9, printed p. 36 (PDF p. 38), https://arxiv.org/pdf/2602.17904. The cited implicit-function formula is proved here algebraically over commutative rational coefficient algebras, by weighted rescaling and nilpotent truncation. The residue argument follows Guoce Xin, arXiv:math/0409190, Theorem 3.7 p. 10 and Lemmas 3.10–3.14 pp. 10–12, https://arxiv.org/pdf/math/0409190. This is the explicit root-coefficient step used by Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893, Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.normalized_implicit_root_coefficient_formula {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (H : Fin n → MvPolynomial (Fin (n+1)) R)
    (hZero : ∀ i,(H i).coeff 0=0)
    (hJac : ∀ i j : Fin n,(H i).coeff (Finsupp.single j.succ 1)=if i=j then 1 else 0)
    (rho : Fin n → PowerSeries R)
    (hConst : ∀ i,PowerSeries.constantCoeff (rho i)=0)
    (hRoot : ∀ i,MvPolynomial.aeval (Fin.cases PowerSeries.X rho) (H i)=0)
    (i : Fin n) (N : ℕ) :
    PowerSeries.coeff N (rho i)=
      ∑ b : Fin n → Fin (2*N+1),
        if (∑ j : Fin n,(b j).val) ≤ 2*N then
          (-1 : R)^(∑ j : Fin n,(b j).val)*
            (MvPolynomial.X i.succ*
              (∏ j : Fin n,(H j-MvPolynomial.X j.succ)^((b j).val))*
              (Matrix.of (fun a j : Fin n=>MvPolynomial.pderiv j.succ (H a))).det).coeff
              (Finsupp.single 0 N+
                (Finsupp.onFinset Finset.univ (fun j=>(b j).val)
                  (by intro j hj;exact Finset.mem_univ j)).mapDomain Fin.succ)
        else 0 := by sorry
