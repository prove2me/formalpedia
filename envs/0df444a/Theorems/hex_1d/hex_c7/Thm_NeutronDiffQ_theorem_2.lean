-- Prove2me | Theorems.hex_1d.hex_c7.Thm_NeutronDiffQ_theorem_2
-- name    : NeutronDiffQ.theorem_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:52.47841+00:00
-- url     : https://prove2.me/theorems/1dc71b02-c740-5064-89f9-4bb80db8d070
-- title:
--   Theorem 2 — stiffness matrix $L$: $\lambda_{\min}=\Omega(h^3)$, $\lambda_{\max}=O(h)$, $\kappa=O(h^{-2})$
-- statement:
--   For the neutron diffusion data of Problem 1 and $h=1/n$, the stiffness matrix $L_{\mathbf m\mathbf m'}=\int_\Omega D\,\nabla\varphi_{\mathbf m}\cdot\nabla\varphi_{\mathbf m'}$ of Problem 4 satisfies, as $h\to0$,
--   $$\lambda_{\min}(L)=\Omega(h^3),\qquad \lambda_{\max}(L)=O(h),\qquad \kappa(L)=O\big((1/h)^2\big).$$
--   The constants depend only on the coefficient data (through $D_{\min},D_{\max}$), not on $h$.
--
--   The condition number of $L$ is what makes direct inversion expensive and motivates the BPX preconditioner.
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 2, p. 12

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 2** (arXiv:2604.05098v2, p. 12). For the stiffness matrix `L` of Problem 4, the
minimum eigenvalue is `Ω(h³)`, the maximum eigenvalue is `O(h)`, and the condition number is
`O((1/h)²)`, as `h = 1/n → 0`; the constants depend only on the coefficient data. -/
theorem theorem_2 (data : NeutronData) :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMin (stiffMat data n) ∧
      eigMax (stiffMat data n) ≤ C * (1 / (n : ℝ)) ∧
      condNum (stiffMat data n) ≤ K * (n : ℝ) ^ 2 := by sorry

end NeutronDiffQ
