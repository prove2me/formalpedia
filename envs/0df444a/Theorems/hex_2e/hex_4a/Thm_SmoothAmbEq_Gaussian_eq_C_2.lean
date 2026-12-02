-- Prove2me | Theorems.hex_2e.hex_4a.Thm_SmoothAmbEq_Gaussian_eq_C_2
-- name    : SmoothAmbEq.Gaussian.eq_C_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:10:23.767166+00:00
-- url     : https://prove2.me/theorems/2e4a8e52-a277-5714-a38b-256640d21708
-- title:
--   Inequality (C.2): (β^z_s)² ≤ 3σ₀⁴[ζ(t)⁻²β² + z²σ⁻⁴(s−t)² + σ⁻²(W_s−W_t)²]
-- statement:
--   Let $\sigma,\sigma_0>0$, $\zeta(s)=\sigma^2\sigma_0^2/(\sigma^2+s\sigma_0^2)$, and let $\beta^z$ be the posterior-mean process started at $\beta^z_t=\beta$, given by (C.1):
--   $$\beta^z_s=\zeta(s)\Big[\zeta(t)^{-1}\beta+z\sigma^{-2}(s-t)+\sigma^{-1}(W_s-W_t)\Big],\qquad s\ge t\ge0.$$
--
--   **Claim (C.2).** For all $0\le t\le s$ and every path,
--   $$(\beta^z_s)^2\le3\sigma_0^4\Big[\zeta(t)^{-2}\beta^2+z^2\sigma^{-4}(s-t)^2+\sigma^{-2}(W_s-W_t)^2\Big].$$
--
--   This pathwise bound separates the contributions of the initial value, the drift $z$ and the Brownian increment. It is the starting point of both exponential-moment estimates (C.3) and (C.4) of Lemma C.1.
--
--   **Formalization Note** The statement is pathwise: it holds for every $\omega$, with no probabilistic assumption on $W$.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix C (Some Results on β^z), inequality (C.2), derived from the closed form (C.1)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_68.hex_91.Def_SmoothAmbEq_Gaussian_InsideSystem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace SmoothAmbEq.Gaussian

/-- Inequality (C.2), Appendix C: for `0 ≤ t ≤ s` and every path,
`(β^z_s)² ≤ 3σ₀⁴[ζ(t)⁻²β² + z²σ⁻⁴(s - t)² + σ⁻²(W_s - W_t)²]`, where `β^z` is given by (C.1)
with `β^z_t = β`. -/
theorem eq_C_2 (M : Model) {Ω : Type*} (W : ℝ≥0 → Ω → ℝ) (z β : ℝ) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) (ω : Ω) :
    betaZ M W z t β s ω ^ 2 ≤ 3 * M.σ₀ ^ 4 * ((M.ζ t ^ 2)⁻¹ * β ^ 2 + z ^ 2 * (M.σ ^ 4)⁻¹ * (s - t) ^ 2
      + (M.σ ^ 2)⁻¹ * (W s.toNNReal ω - W t.toNNReal ω) ^ 2) := by
  sorry

end SmoothAmbEq.Gaussian
