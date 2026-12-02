-- Prove2me | Theorems.hex_47.hex_a2.Thm_SmoothAmbEq_Gaussian_step_2_growth_bounds
-- name    : SmoothAmbEq.Gaussian.step_2_growth_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:15:39.713863+00:00
-- url     : https://prove2.me/theorems/47a27e81-48f2-573d-920c-bb350ec9b81c
-- title:
--   Growth bounds for $g^z$, $g^z_x$, $g^z_\beta\zeta$ (Appendix G, Step 2)
-- statement:
--   Assume the hypotheses of Theorem 5.5, and let $g^z(s,x,\beta)=-\frac1k\exp\{-b(s)x+f^z(s,\beta)\}$ be the candidate value function (5.8)–(5.9), where $b(s)=ke^{r(T-s)}$ and $f^z(s,\beta)=\tfrac12m_1(s)\beta^2+m_2(s)\beta z+\tfrac12m_3(s)z^2+m_4(s)\beta+m_5(s)z+m_6(s)$. Then for every $\varepsilon>0$ there exist constants $C_1=C_{1,\varepsilon}>0$ and $C_2=C_{2,\varepsilon}>0$ such that for all $z\in\mathbb R$, $s\in[0,T]$ and $x,\beta\in\mathbb R$:
--
--   1. $|g^z(s,x,\beta)|\le C_1\exp\left(-b(s)x+C_2\beta^2+\varepsilon z^2\right)$;
--   2. $|g^z_x(s,x,\beta)|=b(s)\,|g^z(s,x,\beta)|\le C_1\exp\left(-b(s)x+C_2\beta^2+\varepsilon z^2\right)$;
--   3. $$|g^z_\beta(s,x,\beta)\,\zeta(s)|=\zeta(s)\,|m_1(s)\beta+m_2(s)z+m_4(s)|\,|g^z(s,x,\beta)|\le C_1\exp\left(-b(s)x+C_2\beta^2+\varepsilon z^2\right).$$
--
--   These are the growth estimates of Step 2 of the proof of Theorem 5.5 (Appendix G). They reduce the square-integrability of the stochastic integrands $g^z_x\pi$ and $g^z_\beta\zeta$, and later the integrability of the generator, to the moment bounds (5.4)–(5.5) of admissible strategies and to Lemma C.1. The decisive structural input is $m_3\le 0$ (Proposition 5.4), which makes the $z^2$-coefficient of $f^z$ nonpositive, so that only an arbitrarily small factor $e^{\varepsilon z^2}$ is lost.
--
--   **Formalization Note** The paper states the bounds for $s\in[t,T]$; here they hold uniformly for $s\in[0,T]$. The partial derivatives are Mathlib's `deriv` of the corresponding one-variable sections of `gz`, and the factor $|\pi|$ multiplying the first bound in the source is omitted, since it multiplies both sides.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, p. 39, Appendix G (proof of Theorem 5.5), Step 2, the two displayed estimates following 'By (5.8)--(5.9) and m_3(s)<0'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set

namespace SmoothAmbEq.Gaussian

/-- Appendix G, Step 2, p. 39. Under the hypotheses of Theorem 5.5, for every `ε > 0` there
are `C₁, C₂ > 0` such that for all `z ∈ ℝ`, `s ∈ [0, T]` and `x, β ∈ ℝ`, with `b(s) = k e^{r(T-s)}`,
`|g^z|`, `|g^z_x|` and `|g^z_β ζ(s)|` at `(s, x, β)` are at most `C₁ exp(-b(s)x + C₂β² + εz²)`. -/
theorem step_2_growth_bounds (M : Model) (a : ℝ) (ha : IsAlphaStar M a)
    (hα : max a (1 - 1 / 2 * (M.σ ^ 2 / (M.σ₀ ^ 2 * M.T))) < M.α) (c : Coeffs)
    (hc : SolvesODE510 M c) :
    ∀ ε > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ C₂ > (0 : ℝ), ∀ z : ℝ, ∀ s ∈ Icc 0 M.T, ∀ x β : ℝ,
      |gz M c z s x β| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * β ^ 2 + ε * z ^ 2) ∧
      |deriv (fun y => gz M c z s y β) x| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * β ^ 2 + ε * z ^ 2) ∧
      |deriv (fun b => gz M c z s x b) β * M.ζ s| ≤
          C₁ * Real.exp (-M.k * Real.exp (M.r * (M.T - s)) * x + C₂ * β ^ 2 + ε * z ^ 2) := by
  sorry

end SmoothAmbEq.Gaussian
