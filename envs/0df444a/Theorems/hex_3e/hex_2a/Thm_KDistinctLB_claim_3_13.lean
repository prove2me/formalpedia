-- Prove2me | Theorems.hex_3e.hex_2a.Thm_KDistinctLB_claim_3_13
-- name    : KDistinctLB.claim_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:57.596385+00:00
-- url     : https://prove2.me/theorems/3e2ad60a-ae1b-50fb-a9a7-a9b0b2a66630
-- title:
--   Claim 3.13 — for a dual polynomial of degree $2T$, $\Upsilon\mathcal X_{\le T}$ is $1/\sqrt2$-anti-concentrated
-- statement:
--   Let $q=2$, let $\theta$ be a dual polynomial of degree $2T$ ($\sum_x|\theta(x)|=1$ and $|\theta\rangle\perp\mathcal X_{\le 2T}$), let $p_y=|\theta(y)|$ and $g(y)=1$ iff $\theta(y)\ge0$. For the problem of evaluating $g$ under $p$ (no hidden types, $R=\{0,1\}$, $M_r=g^{-1}(r)$), the subspace
--   $$\Upsilon\mathcal X_{\le T}$$
--   is $1/\sqrt2$-anti-concentrated: $\|M_r\Upsilon\phi\|\le\tfrac1{\sqrt2}\|\Upsilon\phi\|$ for $r\in\{0,1\}$ and $\phi\in\mathcal X_{\le T}$.
--
--   Differences from the source:
--   - encoding: operators on X, Y and their tensor products with A → matrices on ℂ^{ℤ_q^n}, ℂ^I and on product index types; Υ acts as Υ ⊗ I_A and U_t as I ⊗ U_t; reason: ℂ^ι ⊗ ℂ^κ = ℂ^{ι×κ}; the paper also omits the identities on extra registers (p. 12)
-- source:
--   A. Belovs, Tight Quantum Lower Bound for k-Distinctness, arXiv:2604.05133v2, p. 19, Claim 3.13

import Mathlib
import Definitions.hex_66.hex_c4.Def_KDistinctLB_QueryModel
import Definitions.hex_4e.hex_f5.Def_KDistinctLB_HiddenProblem
import Definitions.hex_1e.hex_08.Def_KDistinctLB_DualPoly

open Classical

namespace KDistinctLB

/-- **Claim 3.13** (arXiv:2604.05133v2, p. 19). Let `θ` be a dual polynomial of degree `2T`,
`p_y = |θ(y)|` and `g(y) = 1 ⇔ θ(y) ≥ 0`. For the problem of evaluating `g` under `p`, the space
`ΥX_{≤T}` is `1/√2`-anti-concentrated. -/
theorem claim_3_13 {n : ℕ} (T : ℕ) (θ : Inp n 2 → ℝ) (hθ : IsDualPoly (2 * T) θ) :
    (boolProblem θ (gOf θ)).IsACSub (1 / Real.sqrt 2)
      (Submodule.map (Matrix.toEuclideanLin (boolProblem θ (gOf θ)).Ups) (Xle n 2 T)) := by sorry

end KDistinctLB
