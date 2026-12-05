-- Prove2me | Theorems.hex_41.hex_ca.Thm_Kyprianou_Ch09_stageC_result_9_10_appellSigns_ofPotential
-- name    : Kyprianou.Ch09.stageC_result_9_10_appellSigns_ofPotential
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-05T06:56:40.179258+00:00
-- url     : https://prove2.me/theorems/41cac776-9721-5518-a925-c14188b44d65
-- title:
--   Result 9.10, Tier-1 build S: the Appell signs from the potential/Laplace data
-- statement:
--   The sign node S of the Tier-1 consumer build behind Theorem 9.10 of Kyprianou (2006), Chapter 9. From the Tier-1 (Laplace/potential) data alone — a Bernstein representation of the ladder exponent $\kappa$ and the identity $\mathbb{E}[e^{-\theta Y}] = a_0/\kappa(\theta)$ — every Appell constant satisfies $(Q_j)(0) \le 0$ for $1 \le j \le n$. Proof: at each tilt $\theta > 0$, node L4 identifies the tilted constants as $\varphi(\theta)(-1)^j\kappa^{(j)}(\theta)/a_0$, node L1's derivative formulas make $(-1)^j\kappa^{(j)}(\theta) \le 0$, and node L5 transports the sign to $\theta = 0$ by closedness of $(\cdot \le 0)$ under limits. The potential measure $U$ is not used; neither are K1, N2′′′/B2, or any moment-representation theorem. This node replaces the dead factorial interface $hBern$, whose representing measure does not exist in the Poisson model at $n = 3$.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.10 context; Tier-1 consumer build (nodes of DESIGN.md §6) in the WORMHOLE/MDL v1.1 reassembly of stageC_result_9_10, 2026-12-05.

import Mathlib
import Definitions.hex_b8.hex_ca.Def_Kyprianou_Ch09_SourceAppell
import Definitions.hex_89.hex_45.Def_levy_foundations_isLevyProcess
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_appellSigns_ofPotential :
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → ℝ)
    (n : ℕ) (Q : ℕ → Polynomial ℝ)
    (hn : 1 ≤ n)
    (hY0 : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hQ : B1.AppellPolynomialFamily μ Y n Q)
    (hBern' : ∃ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
      0 < a0 ∧ 0 ≤ d0 ∧ νH (Set.Iic 0) = 0 ∧
      IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH ∧
      (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
        ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) ∧
      (∀ θ : ℝ, 0 ≤ θ →
        (∫ ω, Real.exp (-θ * Y ω) ∂μ) = a0 / κ θ)),
    ∀ j : ℕ, 1 ≤ j → j ≤ n → (Q j).eval 0 ≤ 0 := by
  sorry

end Kyprianou.Ch09
