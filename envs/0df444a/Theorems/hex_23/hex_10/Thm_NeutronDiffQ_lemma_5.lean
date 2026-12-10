-- Prove2me | Theorems.hex_23.hex_10.Thm_NeutronDiffQ_lemma_5
-- name    : NeutronDiffQ.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:03.078353+00:00
-- url     : https://prove2.me/theorems/2310a6a5-95b3-5b84-b6f6-3b6f347a8f04
-- title:
--   Lemma 5 — element mass matrix: $\lambda_{\min}=h^3/216$, $\lambda_{\max}=27h^3/216$, $\kappa=27$
-- statement:
--   Let $t$ be a cube of side $h>0$ and let $\varphi^t_{ijk}$, $i,j,k\in\{1,2\}$, be the 8 trilinear Lagrange basis functions of $t$. The $8\times8$ element mass matrix $M^t_{ijk,i'j'k'}=\int_t\varphi^t_{ijk}\varphi^t_{i'j'k'}\,dx$ (37) satisfies
--   1. $\lambda_{\min}(M^t)=h^3/216$;
--   2. $\lambda_{\max}(M^t)=27\cdot h^3/216$;
--
--   hence $\kappa(M^t)=27$.
--
--   This local bound gives the lower bound on the nonzero block of the fission matrix (Theorem 4).
--
--   Differences from the source:
--   - encoding: local indices i, j, k ∈ {1, 2} → s ∈ {0, 1}³ (0 = the function equal to 1 at the left end of each edge); reason: relabelling of the basis; the spectrum does not depend on it
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 5, p. 13

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 5** (arXiv:2604.05098v2, p. 13). For every cube `t` of side `h > 0`, the 8 × 8 element
mass matrix `M^t` has minimum eigenvalue `h³/216`, maximum eigenvalue `27 · h³/216`, and
condition number `27`. -/
theorem lemma_5 (a : Fin 3 → ℝ) (h : ℝ) (hh : 0 < h) :
    eigMin (elemMass a h) = h ^ 3 / 216 ∧
    eigMax (elemMass a h) = 27 * (h ^ 3 / 216) ∧
    condNum (elemMass a h) = 27 := by sorry

end NeutronDiffQ
