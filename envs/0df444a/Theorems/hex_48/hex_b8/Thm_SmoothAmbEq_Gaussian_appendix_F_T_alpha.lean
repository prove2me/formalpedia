-- Prove2me | Theorems.hex_48.hex_b8.Thm_SmoothAmbEq_Gaussian_appendix_F_T_alpha
-- name    : SmoothAmbEq.Gaussian.appendix_F_T_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:21:26.955756+00:00
-- url     : https://prove2.me/theorems/48b8fe3e-87fa-5a59-b46a-a754f235e583
-- title:
--   $T_\alpha=\sigma^2\zeta(T)^{-1}\Psi(1)=(T+\sigma_0^{-2}\sigma^2)\int_0^\infty e^{-x}(1+(1-\alpha)x)^{\alpha/(1-\alpha)}dx$
-- statement:
--   Let $\psi(x)=e^{\frac{x}{1-x}}(1-x)^{\frac{\alpha-2}{\alpha-1}}(1-\alpha x)^{\frac{\alpha}{\alpha-1}}$ and $\Psi(x)=\int_0^x\psi(s)^{-1}ds$, as in the proof of Proposition 5.4, and recall $\zeta(T)=\frac{\sigma^2\sigma_0^2}{\sigma^2+T\sigma_0^2}$.
--
--   **Claim.** If $\alpha<1$, then
--   $$T_\alpha:=\sigma^2\zeta(T)^{-1}\Psi(1)=\big(T+\sigma_0^{-2}\sigma^2\big)\int_0^\infty e^{-x}\big(1+(1-\alpha)x\big)^{\frac{\alpha}{1-\alpha}}\,dx .$$
--
--   The quantity $T_\alpha$ is the maximal time on which the reversed equation (F.11) $\bar m_2'=\sigma^{-2}\zeta(T)\psi(\bar m_2)$, $\bar m_2(0)=0$, has a solution with $\bar m_2<1$. The identity converts it into the integral of equation (5.17): $\alpha^*$ is exactly the exponent for which $T_{\alpha^*}=T$. It is the starting point of the analysis of the cases $\alpha\in(0,1)$ and $\alpha<0$ in the proof of Proposition 5.4(c).
--
--   **Formalization Note** $\Psi(1)$ is the interval integral of $1/\psi$ over $[0,1]$, and the right-hand side is a Bochner integral over $(0,\infty)$. The identity is the change of variables $s=x/(1+x)$; it holds as an equality of Bochner integrals, with no separate finiteness assumption.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4), case α < 1: the display defining T_α ≜ σ²ζ(T)^{-1}Ψ(1) = (T + σ₀^{-2}σ²)∫₀^∞ e^{-x}(1+(1-α)x)^{α/(1-α)} dx

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set MeasureTheory

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), definition of `T_α` for `α < 1`:
`T_α := σ² ζ(T)⁻¹ Ψ(1) = (T + σ₀⁻²σ²) ∫₀^∞ e^{-x} (1 + (1 - α)x)^{α/(1-α)} dx`. -/
theorem appendix_F_T_alpha (M : Model) (hα : M.α < 1) :
    M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1
      = (M.T + M.σ ^ 2 / M.σ₀ ^ 2)
        * ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (1 + (1 - M.α) * x) ^ (M.α / (1 - M.α)) := by
  sorry

end SmoothAmbEq.Gaussian
