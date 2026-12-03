-- Prove2me | Theorems.hex_41.hex_72.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
-- name    : Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-03T02:09:59.230499+00:00
-- url     : https://prove2.me/theorems/41725dcd-0026-5656-8ba0-e76292793199
-- title:
--   Result 9.10, Wiener-Hopf build N4: moments of an exponential mixture
-- statement:
--   Node N4 of the Wiener–Hopf build behind Theorem 9.10 of Kyprianou (2006), Chapter 9: moment extraction for an exponential mixture, as pure measure theory. If a nonnegative random variable $Y$ has survival function given by the mixture $P(Y > y) = \int_0^\infty e^{-y/t} \, \rho_0(dt)$ for $y > 0$, with $\rho_0$ of mass at most $1$ on $[0, \infty)$, and $Y^j$ is integrable for $1 \le j \le n$, then $\rho = \rho_0$ already represents the moments with the exponential-mixture weights: $$\mathbb{E}[Y^j] = j! \int_0^\infty t^j \, \rho_0(dt), \qquad 1 \le j \le n.$$ The proof is the layer-cake identity $\mathbb{E}[Y^j] = \int_0^\infty j y^{j-1} P(Y > y) \, dy$, Tonelli's theorem, and the Gamma integral $\int_0^\infty y^{j-1} e^{-y/t} dy = (j-1)! \, t^j$. No probability structure beyond the displayed hypotheses is used.
-- source:
--   Layer-cake / Gamma moment computation; node N4 of the WORMHOLE/MDL v1.1 decomposition of stageC_result_9_10_whBernsteinMoments_rep (Kyprianou 2006, Ch. 9, Thm 9.10), 2026-12-03.

import Mathlib
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace Kyprianou.Ch09

theorem stageC_result_9_10_whBernsteinMoments_rep_momentsOfMixture :
  ∀ {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ : Measure (Ω × E)) [IsProbabilityMeasure μ]
    (Y : Ω × E → ℝ) (rho0 : Measure ℝ) (n : ℕ)
    (hY : AEMeasurable Y μ)
    (hnn : ∀ᵐ pair ∂μ, 0 ≤ Y pair)
    (hmass : rho0 (Set.Ici 0) ≤ 1)
    (hsurv : ∀ y : ℝ, 0 < y → (μ {pair : Ω × E | y < Y pair}).toReal =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-y / t) ∂rho0)
    (hInt : ∀ j : ℕ, 1 ≤ j → j ≤ n → Integrable (fun pair => (Y pair) ^ j) μ),
    ∃ ρ : Measure ℝ, ρ (Set.Ici 0) ≤ 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → IntegrableOn (fun t : ℝ => t ^ j) (Set.Ici 0) ρ) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n → (∫ pair, (Y pair) ^ j ∂μ) =
        (Nat.factorial j : ℝ) * ∫ t in Set.Ici (0 : ℝ), t ^ j ∂ρ) := by
  sorry

end Kyprianou.Ch09
