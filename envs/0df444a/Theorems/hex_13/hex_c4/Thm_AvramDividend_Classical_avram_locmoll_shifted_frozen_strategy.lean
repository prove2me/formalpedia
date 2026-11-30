-- Prove2me | Theorems.hex_13.hex_c4.Thm_AvramDividend_Classical_avram_locmoll_shifted_frozen_strategy
-- name    : AvramDividend.Classical.avram_locmoll_shifted_frozen_strategy
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:29:20.314307+00:00
-- url     : https://prove2.me/theorems/13c4bc58-a17c-58ce-841e-e0a96babc53f
-- title:
--   Admissibility and positive reserve before a frozen dividend clock with increased initial capital
-- statement:
--   Freezing an admissible dividend strategy at a clock no later than original ruin and increasing the initial reserve by a positive amount preserves admissibility at infinite cap. Before that clock its postpayment reserve is bounded below by the added capital, and shifted ruin cannot precede the clock.
-- source:
--   Supporting 86a88792-93f3-4f00-b45d-6c5293c328a5; right-continuous stopped dividend strategy and reserve translation.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_shifted_frozen_strategy
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (Y : SpectrallyNegativeLevy P 𝓕.rightCont) (hYX : Y.X = X.X)
    (x e : ℝ) (hx : 0 ≤ x) (he : 0 < e)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissible X x D)
    (τ : Ω → ℝ≥0) (hτ : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (E : ℝ≥0 → Ω → ℝ) (hE : IsDividendStrategy 𝓕.rightCont E)
    (hEq : ∀ t ω, E t ω = D (min t (τ ω)) ω)
    (hRpre : ∀ ω t, t < τ ω → rightLimit E t ω = rightLimit D t ω)
    (hRpost : ∀ ω t, τ ω ≤ t → rightLimit E t ω = D (τ ω) ω) :
    IsAdmissibleLe Y (x+e) ⊤ E ∧
      (∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime Y (x+e) E ω) ∧
      (∀ ω t, t < τ ω → e ≤ x+e+Y.X t ω-rightLimit E t ω) := by sorry
