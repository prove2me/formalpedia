-- Prove2me | Theorems.hex_1e.hex_dc.Thm_APSCounting893_Main_laurent_jacobian_residue_identities
-- name    : APSCounting893.Main.laurent_jacobian_residue_identities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:10:36.253632+00:00
-- url     : https://prove2.me/theorems/1edc0fe7-5539-56df-a005-725a9888e770
-- title:
--   Laurent monomial Jacobians and zero residue of a Jacobian
-- statement:
--   Let $R$ be a commutative ring. For Laurent monomials
--   $$F_i=a_iX^{e_i},\qquad e_i\in\mathbb Z^n,$$
--   write $E=(e_{ij})_{i,j<n}$ and $\mathbf1=(1,\ldots,1)$. Their actual formal Jacobian satisfies
--   $$J(F_1,\ldots,F_n)=
--   \det(E)\left(\prod_{i<n}a_i\right)X^{\sum_{i<n}e_i-\mathbf1}.$$
--   This identity includes $n=0$.
--
--   For $n>0$ and arbitrary finite Laurent polynomials $F_1,\ldots,F_n$, one has
--   $$\operatorname{Res}_X J(F_1,\ldots,F_n)=0.$$
--   Residue means the coefficient of $X_1^{-1}\cdots X_n^{-1}$. No characteristic or domain hypothesis is imposed on $R$.
--
--   These identities are the monomial and multilinear foundations for formal residue change of variables, used to prove the explicit implicit-root coefficient formula.
-- source:
--   Guoce Xin, A residue theorem for Malcev–Neumann series, Advances in Applied Mathematics 35 (2005), 271–293; arXiv:math/0409190, Lemmas 3.11–3.12, p. 11, https://arxiv.org/pdf/math/0409190. Finite Laurent-polynomial specialization, with the same monomial and multilinearity proof, of the residue argument for the implicit coefficient formula quoted by Andrews–Garg–Schost arXiv:2602.17904 Lemma 5.9, supporting Agarwal–Hari–Pandey–Shukla STOC 2027 submission #893 Theorem 6.4.

import Definitions.hex_0c.hex_32.Def_APSCounting893_Main_FormalLaurentResidueData
set_option autoImplicit false
open APSCounting893.Main

theorem APSCounting893.Main.laurent_jacobian_residue_identities {R : Type} [CommRing R] {n : ℕ} :
    (∀ (e : Fin n → (Fin n →₀ ℤ)) (a : Fin n → R),
      laurentJacobian (fun i=>AddMonoidAlgebra.single (e i) (a i))=
        AddMonoidAlgebra.single ((∑ i : Fin n,e i)+laurentResidueExponent n)
          (((Matrix.of (fun i j=>e i j)).det : ℤ)*(∏ i : Fin n,a i))) ∧
      (0 < n → ∀ F : Fin n → MultivariateLaurent n R,laurentResidue (laurentJacobian F)=0) := by sorry
