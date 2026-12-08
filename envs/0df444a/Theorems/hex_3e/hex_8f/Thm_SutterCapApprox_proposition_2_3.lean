-- Prove2me | Theorems.hex_3e.hex_8f.Thm_SutterCapApprox_proposition_2_3
-- name    : SutterCapApprox.proposition_2_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:36.182887+00:00
-- url     : https://prove2.me/theorems/3e8f626f-f217-525e-8d75-1d43ce0ba4ee
-- title:
--   Proposition 2.3: $\nabla F(\lambda)=-2^{-\lambda}/\operatorname{tr}2^{-\lambda}$ is $2$-Lipschitz in Frobenius norm
-- statement:
--   For every $M\ge1$ the gradient $\nabla F(\lambda)=-2^{-\lambda}/\operatorname{tr}2^{-\lambda}$ of (10), $\lambda\in H^M$, is Lipschitz continuous with respect to the Frobenius norm with Lipschitz constant $2$: $\|\nabla F(\lambda)-\nabla F(\lambda')\|_F\le2\|\lambda-\lambda'\|_F$ for all $\lambda,\lambda'\in H^M$.
--
--   Differences from the source:
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 2.3, p. 5

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 2.3 (Lipschitz constant of `∇F`), arXiv:1407.8202v1, p. 5. The gradient
`∇F(λ) = −2^{−λ} / tr 2^{−λ}` of (10) is Lipschitz continuous on `H^M` with respect to the
Frobenius norm with Lipschitz constant `2`. -/
theorem proposition_2_3 {M : ℕ} (hM : 1 ≤ M) (lam lam' : Matrix (Fin M) (Fin M) ℂ)
    (hlam : lam.IsHermitian) (hlam' : lam'.IsHermitian) :
    frobNorm (gradF lam - gradF lam') ≤ 2 * frobNorm (lam - lam') := by sorry

end SutterCapApprox
