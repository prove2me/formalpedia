-- Prove2me | Theorems.hex_47.hex_8e.Thm_APSCounting893_Main_finite_laurent_residue_change
-- name    : APSCounting893.Main.finite_laurent_residue_change
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:30:30.162649+00:00
-- url     : https://prove2.me/theorems/478e0ee8-85e2-51bf-8007-6ebf3c35547d
-- title:
--   Formal residue change of variables for nilpotent Laurent perturbations
-- statement:
--   Let $R$ be a commutative $\mathbb Q$-algebra, and let $U_1,\ldots,U_n$ be units in the finite Laurent polynomial ring
--   $$A=R[X_1^{\pm1},\ldots,X_n^{\pm1}].$$
--   Suppose that each $U_i/X_i-1$ is nilpotent. For every finite Laurent polynomial $p\in A$,
--   $$\operatorname{Res}_X p(U_1,\ldots,U_n)
--   \det\left(\frac{\partial U_i}{\partial X_j}\right)_{i,j}
--   =\operatorname{Res}_X p(X_1,\ldots,X_n).$$
--   Substitution is the actual finite sum $\sum_e a_e\prod_i U_i^{e_i}$, and residue is the coefficient of $X_1^{-1}\cdots X_n^{-1}$. There is no common nilpotence-order hypothesis and no field or domain hypothesis on $R$. The empty-variable case is included.
--
--   This finite algebraic change-of-variables theorem applies over truncated parameter rings, where normalized polynomial maps are nilpotent perturbations of the coordinates. It supplies the residue identity needed for explicit formal-root coefficient extraction.
-- source:
--   Guoce Xin, A residue theorem for Malcev–Neumann series, Advances in Applied Mathematics 35 (2005), 271–293; arXiv:math/0409190, Theorem 3.7, p. 10, and Lemmas 3.10–3.14, pp. 10–12, https://arxiv.org/pdf/math/0409190. Finite Laurent specialization with nilpotent perturbations and rational coefficient algebra, proved by the same Jacobian, primitive and logarithm identities. This is an algebraic change-of-variables step toward the explicit implicit-root formula quoted by Andrews–Garg–Schost arXiv:2602.17904 Lemma 5.9, supporting Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
import Mathlib.Data.Rat.Cast.Defs
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.finite_laurent_residue_change {R : Type} [CommRing R] [Algebra ℚ R]
    {n : ℕ} (u : Fin n → (MultivariateLaurent n R)ˣ)
    (hNil : ∀ i,IsNilpotent ((u i : MultivariateLaurent n R)*
      AddMonoidAlgebra.single (-Finsupp.single i (1 : ℤ)) 1-1))
    (p : MultivariateLaurent n R) :
    laurentResidue ((p.coeff.sum (fun e a=>a •
      (∏ i : Fin n,(↑(u i^(e i)) : MultivariateLaurent n R))))*
      laurentJacobian (fun i=>(u i : MultivariateLaurent n R)))=laurentResidue p := by sorry
