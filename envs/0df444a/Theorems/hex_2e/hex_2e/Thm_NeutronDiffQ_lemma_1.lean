-- Prove2me | Theorems.hex_2e.hex_2e.Thm_NeutronDiffQ_lemma_1
-- name    : NeutronDiffQ.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:52.730517+00:00
-- url     : https://prove2.me/theorems/2e2ee1f1-7b2c-55b4-b803-db82f58721d9
-- title:
--   Lemma 1 — extreme eigenvalues of the 1D mass matrix are $\Theta(h)$
-- statement:
--   Let $h=1/n$ and let $M^{(1)}$ be the 1D finite element mass matrix $M^{(1)}_{ii'}=\int_0^1\varphi_i\varphi_{i'}\,dx$ (Definition 5). As $h\to0$,
--   $$\lambda_{\min}(M^{(1)})=\Theta(h),\qquad \lambda_{\max}(M^{(1)})=\Theta(h),\qquad \kappa(M^{(1)})=\Theta(1).$$
--   Each $\Theta$ means: there are constants $0<c\le C$ and $N$ with $c\,g(h)\le\cdot\le C\,g(h)$ for all $n\ge N$.
--
--   The well-conditioning of the mass matrix is the base case for the conditioning of the matrices $A$ and $C$.
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 1, p. 11

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 1** (arXiv:2604.05098v2, p. 11). The minimum and maximum eigenvalues of the 1D mass
matrix `M^(1)` are both `Θ(h)`, and its condition number is `Θ(1)`, as `h = 1/n → 0`. -/
theorem lemma_1 :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ≤ eigMin (massMat 1 n) ∧ eigMin (massMat 1 n) ≤ C * (1 / (n : ℝ))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ≤ eigMax (massMat 1 n) ∧ eigMax (massMat 1 n) ≤ C * (1 / (n : ℝ))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c ≤ condNum (massMat 1 n) ∧ condNum (massMat 1 n) ≤ C) := by sorry

end NeutronDiffQ
