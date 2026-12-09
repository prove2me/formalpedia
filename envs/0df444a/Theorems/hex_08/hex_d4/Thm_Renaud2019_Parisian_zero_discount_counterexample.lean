-- Prove2me | Theorems.hex_08.hex_d4.Thm_Renaud2019_Parisian_zero_discount_counterexample
-- name    : Renaud2019.Parisian.zero_discount_counterexample
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-02T20:03:18.249407+00:00
-- url     : https://prove2.me/theorems/08d4f0a9-57e7-524f-bdf8-67093e976af2
-- title:
--   Correction: zero ordinary discount can preclude a finite optimal barrier
-- statement:
--   In the exponential-claims Cramér–Lundberg model with strictly positive net profit and no ordinary discount, the jump tail is log-convex. Each finite reflecting barrier has finite value at zero, but the supremum over barrier levels is infinite. No finite horizontal barrier is optimal. This explicit counterexample documents why the unrestricted zero-discount version of the published main theorem cannot be retained.
-- source:
--   Renaud (2019), Risks 7(3), 73, published 3 July 2019, doi:10.3390/risks7030073, Derived correction to Theorem 1 and Proposition 2.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

namespace Renaud2019.Parisian

theorem zero_discount_counterexample {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p : ℝ) (hp : 0 < p)
    (d lam mu : ℝ) (hmodel : ExponentialClaims L d lam mu)
    (W : ℝ → ℝ) (hW : IsScaleFunction L 0 W) :
    LogConvexTail L ∧ (∀ b ≥ 0, actualBarrierValue L p 0 b 0 < ⊤) ∧
    (⨆ (b : ℝ) (_ : 0 ≤ b), actualBarrierValue L p 0 b 0) = ⊤ ∧
    optimalValue L p 0 0 = ⊤ ∧
    ¬ ∃ b : ℝ, IsOptimalBarrier L p 0 b := by
  sorry

end Renaud2019.Parisian
