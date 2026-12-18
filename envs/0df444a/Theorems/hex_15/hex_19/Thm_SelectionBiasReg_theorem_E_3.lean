-- Prove2me | Theorems.hex_15.hex_19.Thm_SelectionBiasReg_theorem_E_3
-- name    : SelectionBiasReg.theorem_E_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:32.103488+00:00
-- url     : https://prove2.me/theorems/15191e28-f163-53be-a20c-fe4c782bfd86
-- title:
--   Theorem E.3 — high-probability $\ell_2$ bound for the IPW OLS estimator
-- statement:
--   There is a universal $C>0$ with the following property. Let $\delta\in(0,1)$, $n_0=(64L^4/(\alpha^2\lambda_{\min}(M)^2))\log(4d/\delta)$ and $n\ge n_0$. Then with probability at least $1-\delta$, $\|\hat\beta-\beta^\star\|_2\le\frac{CL\sigma}{\alpha\lambda_{\min}(M)}\sqrt{(d+\log(4/\delta))/n}$, where $\sigma^2$ is the sub-Gaussian proxy and $M=E[XX^\top]$.
--
--   Differences from the source:
--   - generalization: standing Assumption 4 writes $\mathrm{Var}\,\xi=\sigma^2$ with the same letter as the sub-Gaussian proxy → the variance is only finite and positive; $\sigma$ is the proxy; reason: the theorem says $\sigma^2$ is the proxy; not tying the two covers more
--   - encoding: with probability at least $1-\delta$ → the outer probability of the complement is at most $\delta$; reason: same for measurable events
--   - encoding: estimator (26) and $\lambda_{\min}$ → Mathlib's inverse ($0$ when singular); Rayleigh-quotient minimum; reason: the guarantee concerns the event where $\hat M$ is invertible; same value for symmetric $M$
-- source:
--   Kher, Lee, Mehrotra and Zampetakis, Learning-Enabled Estimation: Tight Characterizations under Sample Selection Biases, arXiv:2609.38608v1, Theorem E.3, p. 65

import Mathlib
import Definitions.hex_f3.hex_2b.Def_SelectionBiasReg_Model
import Definitions.hex_ff.hex_e8.Def_SelectionBiasReg_Classical
import Definitions.hex_55.hex_56.Def_SelectionBiasReg_IV
import Definitions.hex_b7.hex_d4.Def_SelectionBiasReg_IPW

open MeasureTheory ProbabilityTheory

namespace SelectionBiasReg

/-- **Theorem E.3 (Finite-Sample OLS Guarantee)** (Kher, Lee, Mehrotra and Zampetakis,
arXiv:2609.38608v1, Theorem E.3, p. 65). Let `β̂` be the estimator (26) and `β⋆` the target (23).
Fix `δ ∈ (0, 1)` and let `n₀ = (64 L⁴ / (α² λ_min(M)²)) log(4d/δ)`. There is a universal constant
`C > 0` such that for every `n ≥ n₀`, with probability at least `1 − δ`,
`‖β̂ − β⋆‖₂ ≤ (C L σ / (α λ_min(M))) √((d + log(4/δ))/n)`, where `σ²` is the sub-Gaussian variance
proxy and `λ_min(M)` is the smallest eigenvalue of `M = E[XX⊤]`.

**Formalization Note.**
* `C` is quantified before everything else (dimension, probability space, laws, constants, `δ`,
  `n`): it is universal.
* The sample is i.i.d. from Appendix E's instance of Definition 4 (`IPWSample`) with the standing
  Assumptions 4–6 and Assumptions 7 (`ξ` sub-Gaussian with proxy `σ²`, `σ > 0`) and 8
  (`‖X‖₂ ≤ L` a.s., `L > 0`). The theorem's `σ` is the sub-Gaussian proxy, as the statement says;
  the variance in Assumption 4 is only required to be finite and positive.
* "With probability at least `1 − δ`" is: the (outer) probability of the complementary event is at
  most `δ`. The estimator uses Mathlib's matrix inverse (`0` for a singular `M̂`). -/
theorem theorem_E_3 :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (d : ℕ)
        (X : ℕ → Ω → Rd d) (ξ U : ℕ → Ω → ℝ) (s : Rd d → ℝ → ℝ) (β : Rd d) (α σ L δ : ℝ),
        IPWSample P X ξ U → IsSelector s → Assumption4 P (ξ 0) → Assumption5 P (X 0) →
        Assumption6 s α → 0 < σ → HasSubgaussianMGF (ξ 0) (Real.toNNReal (σ ^ 2)) P →
        0 < L → (∀ᵐ ω ∂P, ‖X 0 ω‖ ≤ L) → 0 < δ → δ < 1 →
        ∀ n : ℕ,
          64 * L ^ 4 / (α ^ 2 * lamMin (secondMoment P (X 0)) ^ 2) * Real.log (4 * d / δ) ≤ n →
          P {ω | C * L * σ / (α * lamMin (secondMoment P (X 0))) *
              Real.sqrt ((d + Real.log (4 / δ)) / n) < ‖betaHatN s β X ξ U n ω - β‖}
            ≤ ENNReal.ofReal δ := by sorry

end SelectionBiasReg
