-- Prove2me | Theorems.hex_06.hex_64.Thm_QuadMatIneq_Reduced_lemma_5_3_a_reduction
-- name    : QuadMatIneq.Reduced.lemma_5_3_a_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:25:21.773591+00:00
-- url     : https://prove2.me/theorems/0664e1a2-6103-5586-a7cd-f0d3ef38fcab
-- title:
--   Theorem 5.3(a), reduction step: $\exists L$ with (5.5) $\iff$ (5.9a) and (5.9b)
-- statement:
--   Let $\Phi\in\boldsymbol\Pi_{n,T}$ (so $\Phi$ is symmetric, $\Phi_{22}\le 0$, $\Phi\,|\,\Phi_{22}\ge0$ and $\ker\Phi_{22}\subseteq\ker\Phi_{12}$), let $X=[x(0)\ \cdots\ x(T)]\in\mathbb R^{n\times(T+1)}$ and $U_-\in\mathbb R^{m\times T}$ be data, with $X_-$, $X_+$ the first and last $T$ columns of $X$. Put $\Theta=\Phi_{12}+X_+\Phi_{22}$ and $V=\begin{bmatrix}X_-\\ U_-\end{bmatrix}$.
--
--   Let $P\in\mathbb R^{n\times n}$ with $P>0$ and let $\beta\in\mathbb R$. Then there exists $L\in\mathbb R^{m\times n}$ such that
--
--   $$\begin{bmatrix}P-\beta I&0&0&0\\0&-P&-L^\top&0\\0&-L&0&L\\0&0&L^\top&P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\\0&-U_-\\0&0\end{bmatrix}^\top\ge0 \qquad(5.5)$$
--
--   if and only if both
--
--   $$P-\beta I-[I\ X_+]\Phi[I\ X_+]^\top+\Theta V^\top\big(V\Phi_{22}V^\top\big)^\dagger V\Theta^\top\ge0\qquad(5.9a)$$
--
--   and
--
--   $$\begin{bmatrix}P-\beta I&0\\0&-P\end{bmatrix}-\begin{bmatrix}I&X_+\\0&-X_-\end{bmatrix}\Phi\begin{bmatrix}I&X_+\\0&-X_-\end{bmatrix}^\top\ge0.\qquad(5.9b)$$
--
--   This is the step "it is enough to show that there exists $L$ satisfying (5.5) if and only if (5.9a) and (5.9b) are satisfied" in the proof of Theorem 5.3(a). Combined with Theorem 5.1(a), it turns the LMI (5.5) in $(P,L,\beta)$ into the smaller LMI (5.9) in $(P,\beta)$ alone.
--
--   **Formalization Note** $A\ge0$ is `PosSemidef` (which includes symmetry) and $A^\dagger$ is the Moore–Penrose pseudo-inverse `pinv`. The statement is proved for every real $\beta$; the sign condition $\beta>0$ of the paper is not needed for this equivalence.
-- source:
--   H. J. van Waarde, M. K. Camlibel, J. Eising, H. L. Trentelman, Quadratic matrix inequalities with applications to data-based control, arXiv:2203.12959v3, https://arxiv.org/abs/2203.12959v3, pp. 21-22, proof of Theorem 5.3

import Mathlib
import Definitions.hex_b4.hex_79.Def_QuadMatIneq_Reduced_QMI
import Definitions.hex_aa.hex_23.Def_QuadMatIneq_Reduced_Data
open Matrix

namespace QuadMatIneq.Reduced
theorem lemma_5_3_a_reduction {n m T : ℕ} (Φ : Matrix (Fin n ⊕ Fin T) (Fin n ⊕ Fin T) ℝ)
    (X : Matrix (Fin n) (Fin (T + 1)) ℝ) (Um : Matrix (Fin m) (Fin T) ℝ) (hΦ : InPi Φ)
    (P : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) (hP : P.PosDef) :
    (∃ L : Matrix (Fin m) (Fin n) ℝ, (lmi55 Φ X Um P L β).PosSemidef) ↔
      (lmi59a Φ X Um P β).PosSemidef ∧ (lmi59b Φ X P β).PosSemidef := by sorry
end QuadMatIneq.Reduced
