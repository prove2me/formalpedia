-- Prove2me | Theorems.hex_04.hex_c8.Thm_GPhNGIDiffusion_OccupationCLT_dynkin_martingale_clt
-- name    : GPhNGIDiffusion.OccupationCLT.dynkin_martingale_clt
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-01T07:31:29.547543+00:00
-- url     : https://prove2.me/theorems/04c8d8e8-ed74-5a0f-b4dd-9654668d889c
-- title:
--   Martingale CLT $M_t/\sqrt t\Rightarrow\mathcal N(0,\mu(|\sigma'\nabla f|^2))$
-- statement:
--   Let $X^x$ be the limiting diffusion (1.1) started at $x$, driven by the standard Brownian motion $B$, and let $\mu$ be an invariant probability measure. Let $h:\mathbb R^d\to\mathbb R$ be bounded and measurable, and let $f$ be the solution (3.2) of the Stein equation (3.1),
--   $$f(x)=-\int_0^\infty\big(P_th(x)-\mu(h)\big)\,dt .$$
--   Consider the Dynkin martingale
--   $$M_t=f(X^x_t)-f(x)-\int_0^t\big(h(X^x_s)-\mu(h)\big)\,ds .$$
--   By Itô's formula, as in the proof of Theorem 1.3 (p. 17), $M_t=\int_0^t(\nabla f(X^x_s))'\sigma\,dB_s$. Then $M_t/\sqrt t$ converges weakly to a centred normal law with variance $\mu(|\sigma'\nabla f|^2)$:
--   $$\frac{M_t}{\sqrt t}\Rightarrow\mathcal N\big(0,\mu(|\sigma'\nabla f|^2)\big)\qquad(t\to\infty),$$
--   that is, $\mathbb E\varphi(M_t/\sqrt t)\to\int\varphi\,d\mathcal N(0,\mu(|\sigma'\nabla f|^2))$ for every bounded continuous $\varphi:\mathbb R\to\mathbb R$.
--
--   In the paper this is the step proved by splitting $\int_0^t(\nabla f(X_s^x))'\sigma\,dB_s$ into the martingale differences $U_i=\int_{i-1}^i(\nabla f(X^x_s))'\sigma\,dB_s$ and applying the martingale CLT of McLeish (in the form of Sethuraman, Theorem 2), after verifying the conditions (e:CLT1)–(e:CLT2). Together with $(f(X^x_t)-f(x))/\sqrt t\to0$ in probability, it yields the CLT of Theorem 1.3 by Slutsky's lemma.
--
--   **Formalization Note** The Itô integral is written in its Dynkin form $f(X_t)-f(x)-\int_0^t(h(X_s)-\mu(h))\,ds$, so that no stochastic-integral construction is needed in the statement. The variance is $\int\|\sigma^{\top}\nabla f\|^2\,d\mu$, taken as an element of $\mathbb R_{\ge0}$ (`toNNReal` of the lower integral). Weak convergence is tested against bounded continuous functions, as in §1.4.
-- source:
--   Jin, Pang, Xu, Xu, arXiv:2209.07361v1, proof of Theorem 1.3, pp. 17-19: Ito decomposition f(X_t)-f(x) = int (h-mu h) + int (grad f)' sigma dB and the martingale CLT (Sethuraman Thm 2 / McLeish) giving (1/sqrt t) int (grad f)' sigma dB => N(0, mu(|sigma' grad f|^2))

import Mathlib
import Definitions.hex_49.hex_30.Def_GPhNGIDiffusion_OccupationCLT_Occupation
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT

/-- Martingale CLT in the proof of Theorem 1.3 (p. 17): with `f` the Stein solution (3.2) and
`M_t = f(X^x_t) − f(x) − ∫₀ᵗ (h(X^x_s) − μ(h)) ds` (which equals `∫₀ᵗ (∇f(X^x_s))′σ dB_s` by Itô's
formula), `M_t/√t` converges weakly to `N(0, μ(|σ′∇f|²))` as `t → ∞`. -/
theorem dynkin_martingale_clt {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (hμ : IsInvariant P X μ) (h : E d → ℝ) (hh : Measurable h) (hb : ∃ K : ℝ, ∀ y, |h y| ≤ K)
    (x : E d) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto
      (fun t : ℝ≥0 => ∫ ω, φ ((Real.sqrt t)⁻¹ * (steinSol P X μ h (X x t ω) - steinSol P X μ h x
        - ∫ s in (0 : ℝ)..(t : ℝ), (h (X x s.toNNReal ω) - ∫ y, h y ∂μ))) ∂P)
      atTop
      (𝓝 (∫ z, φ z ∂(gaussianReal 0
        (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ).toNNReal))) := by sorry

end GPhNGIDiffusion.OccupationCLT
