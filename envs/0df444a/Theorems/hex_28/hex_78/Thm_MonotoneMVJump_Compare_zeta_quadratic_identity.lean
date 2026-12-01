-- Prove2me | Theorems.hex_28.hex_78.Thm_MonotoneMVJump_Compare_zeta_quadratic_identity
-- name    : MonotoneMVJump.Compare.zeta_quadratic_identity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:36:33.769646+00:00
-- url     : https://prove2.me/theorems/28781c91-7f83-5caf-997f-49f9143d395c
-- title:
--   p. 26 — $2\zeta(\mu-r)+\zeta^2\sigma^2+\zeta^2\int\gamma^2d\nu=\frac{\sigma^2b^2\rho_W^2}{\Sigma}\frac{H_z^2}{H^2}-\lambda$
-- statement:
--   Let $G=-e^{F}$ solve (20), let $H=-1/G$, and let $\zeta(z,s)=-\big(\mu(z)-r+\sigma(z)b(z)\rho_W H_z/H\big)/\Sigma(z)$ be the coefficient of (38). Then for all $z$ and $s$,
--   $$2\zeta(\mu-r)+\zeta^2\sigma^2+\zeta^2\int_{\mathbb R}\gamma(z,p)^2\,\nu(dp)=\frac{\sigma^2b^2\rho_W^2}{\Sigma}\,\frac{H_z^2}{H^2}-\lambda ,$$
--   with $\mu,\sigma,b,\Sigma,\lambda$ evaluated at $z$ and $\zeta,H,H_z$ at $(z,s)$.
--
--   The left side is the drift rate of $R^2$ in the proof of Theorem 8. The identity turns the second-moment computation $\mathbb E_{z,t}[R_T^2]=H(z,t)$ into an application of the Feynman–Kac Lemma 3 with the potential $g=\frac{\sigma^2b^2\rho_W^2}{\Sigma}\frac{H_z^2}{H^2}-\lambda$ appearing in (42).
--
--   **Formalization Note** In Lean $\int\gamma^2d\nu$ is `M.m z` and $\zeta$ is `zeta`, written with $-G_z/G=H_z/H$. The identity is asserted for every real $(z,s)$; only $\Sigma(z)>0$ and $G\neq0$ are used.
-- source:
--   B. Li, Z. Liang, L. Pang, arXiv:2211.14473v2, p. 26, the identity displayed after the SDE for R_T^2 (proof of Theorem 8)

import Mathlib
import Definitions.hex_0a.hex_e6.Def_MonotoneMVJump_Compare_PDE

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare

/-- The identity below (42), p. 26:
`2ζ(μ − r) + ζ²σ² + ζ² ∫ γ² dν = σ² b² ρ_W²/Σ · (H_z/H)² − λ`. -/
theorem zeta_quadratic_identity {Ω : Type*} [MeasurableSpace Ω] (M : Market Ω)
    (hM : M.Standing) (G : ℝ → ℝ → ℝ) (hG : IsGSolution M G) :
    ∀ z s : ℝ,
      2 * zeta M G z s * (M.μ z - M.r) + zeta M G z s ^ 2 * M.σ z ^ 2
          + zeta M G z s ^ 2 * M.m z
        = M.σ z ^ 2 * M.b z ^ 2 * M.ρW ^ 2 / M.Sig z * (dz (Hf G) z s / Hf G z s) ^ 2
          - M.lam z := by
  sorry

end MonotoneMVJump.Compare
