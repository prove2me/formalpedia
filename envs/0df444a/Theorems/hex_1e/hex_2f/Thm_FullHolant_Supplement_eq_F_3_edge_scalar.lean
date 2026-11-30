-- Prove2me | Theorems.hex_1e.hex_2f.Thm_FullHolant_Supplement_eq_F_3_edge_scalar
-- name    : FullHolant.Supplement.eq_F_3_edge_scalar
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:01:38.165028+00:00
-- url     : https://prove2.me/theorems/1e2feb71-ad77-5e1d-adf7-f37264b16c18
-- title:
--   Equation (F.3) — a $GO(X)$ change of basis scales each $X$-edge by $\lambda$, so $Z_X(D\Omega)=\lambda^{|E(\Omega)|}Z_X(\Omega)$
-- statement:
--   Let $X = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, and let $D$ be a complex $2 \times 2$ matrix with
--   $$D^{\mathsf T} X D = \lambda X .$$
--
--   1. **One edge.** For all vectors $u, v \in \mathbb C^2$ (the two half-edges of an $X$-edge after applying $D$ at both endpoints),
--   $$(Du)^{\mathsf T} X (Dv) = \lambda\, u^{\mathsf T} X v .$$
--   2. **Many edges.** For $E$ edges with half-edge vectors $u_e, v_e$,
--   $$\prod_{e=1}^{E} (Du_e)^{\mathsf T} X (Dv_e) = \lambda^{E} \prod_{e=1}^{E} u_e^{\mathsf T} X v_e .$$
--   3. **Diagonal and anti-diagonal elements of $GO(X)$.**
--   $$\mathrm{diag}(a,b)^{\mathsf T} X\, \mathrm{diag}(a,b) = ab\,X, \qquad \begin{pmatrix} 0 & a \\ b & 0 \end{pmatrix}^{\mathsf T} X \begin{pmatrix} 0 & a \\ b & 0 \end{pmatrix} = ab\,X .$$
--
--   Applying $D$ at every vertex of a closed $X$-grid $\Omega$ replaces each edge pairing $u^{\mathsf T}Xv$ by $(Du)^{\mathsf T}X(Dv)$. By multilinearity of the partition function in its edge pairings, items 1–2 give Equation (F.3), $Z_X(D\Omega) = \lambda^{|E(\Omega)|} Z_X(\Omega)$. Because the edge-count scalar is known, this is a polynomial-time equivalence. Item 3 records the elements of $GO(X)$ used throughout the paper.
--
--   **Formalization Note.** Item 2 is stated for edges whose endpoint tensors are rank one; the general partition function follows by multilinearity. Vectors and matrices are over $\mathbb C$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.2.6, definition of GO(X) and Equation (F.3) ('GO(X) = {D ∈ GL_2(Q) : D^T X D = λX for some λ ∈ Q^×}. If E(Ω) is the edge set, DΩ applies D at every vertex, and D^T X D = λX, then Z_X(DΩ) = λ^{|E(Ω)|} Z_X(Ω)'), p.F-9 (PDF p.27).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace FullHolant.Supplement

theorem eq_F_3_edge_scalar :
    (∀ (D X : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), D.transpose * X * D = lam • X →
      ∀ u v : Fin 2 → ℂ,
        (D.mulVec u) ⬝ᵥ (X.mulVec (D.mulVec v)) = lam * (u ⬝ᵥ (X.mulVec v))) ∧
    (∀ (D X : Matrix (Fin 2) (Fin 2) ℂ) (lam : ℂ), D.transpose * X * D = lam • X →
      ∀ (E : ℕ) (u v : Fin E → Fin 2 → ℂ),
        ∏ e, ((D.mulVec (u e)) ⬝ᵥ (X.mulVec (D.mulVec (v e)))) =
          lam ^ E * ∏ e, ((u e) ⬝ᵥ (X.mulVec (v e)))) ∧
    (∀ a b : ℂ, (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![a, 0; 0, b] =
        (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (∀ a b : ℂ, (!![0, a; b, 0] : Matrix (Fin 2) (Fin 2) ℂ).transpose * !![0, 1; 1, 0] * !![0, a; b, 0] =
        (a * b) • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) := by sorry

end FullHolant.Supplement
