-- Prove2me | Theorems.hex_24.hex_46.Thm_IDPDilation_proposition_23_unique_solution
-- name    : IDPDilation.proposition_23_unique_solution
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:40:04.386137+00:00
-- url     : https://prove2.me/theorems/244697cc-c4c2-53ec-a7cf-79be9a074f93
-- title:
--   Proposition 23 of [Lig26]: $Me_i$ is the only solution of $Ax=M[i;i^2]$ avoiding the columns $j<i$
-- statement:
--   Let $1\le i\le\Gamma$, $M\ge0$, and let $A\in\mathbb Z^{2\times\Gamma}$ have columns $A_j=[j;\,j^2]$. If $x\in\mathbb Z^\Gamma_{\ge0}$ satisfies
--
--   $$Ax=M\begin{bmatrix}i\\ i^2\end{bmatrix},\qquad\text{i.e.}\qquad\sum_jj\,x_j=Mi,\quad\sum_jj^2x_j=Mi^2,$$
--
--   and $x_j=0$ for all $j<i$, then $x=M\,e_i$.
--
--   Equivalently, every solution of $Ax=M[i;i^2]$ other than $Me_i$ assigns a positive value to some $x_j$ with $j<i$; these are the "unique slopes" in the proof of Proposition 23 of [Lig26]. Combined with the steep costs $c_j=L^{\Gamma-j}$, this shows that the value function satisfies $h(M[i;i^2])=Mc_i$ whenever $M<L$.
--
--   **Formalization Note** Columns are 0-indexed (`Fin Γ`), so column $k$ has entries $k+1$, $(k+1)^2$, and the conclusion reads $x_k=M$ if $k+1=i$ and $x_k=0$ otherwise.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix A, p. 31, proof of Proposition 23: 'b = [Mi; Mi^2]. Note that M·e_i is a feasible solution for the latter right-hand side and attains objective value M c_i. If there exists another solution, as a result of the unique slopes of the lines defined by the columns of the constraint matrix, such solution must assign a strictly positive value to some x_j for j < i.'

import Mathlib

namespace IDPDilation

theorem proposition_23_unique_solution (Γ i M : ℕ) (hi1 : 1 ≤ i) (hiΓ : i ≤ Γ) (x : Fin Γ → ℕ)
    (h1 : ∑ j : Fin Γ, ((j : ℕ) + 1) * x j = M * i)
    (h2 : ∑ j : Fin Γ, ((j : ℕ) + 1) ^ 2 * x j = M * i ^ 2)
    (hlow : ∀ j : Fin Γ, (j : ℕ) + 1 < i → x j = 0) :
    ∀ j : Fin Γ, x j = if (j : ℕ) + 1 = i then M else 0 := by sorry

end IDPDilation
