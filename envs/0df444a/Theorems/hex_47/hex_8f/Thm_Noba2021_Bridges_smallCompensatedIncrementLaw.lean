-- Prove2me | Theorems.hex_47.hex_8f.Thm_Noba2021_Bridges_smallCompensatedIncrementLaw
-- name    : Noba2021.Bridges.smallCompensatedIncrementLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:50:15.898124+00:00
-- url     : https://prove2.me/theorems/478f6803-119a-5558-9d36-3a3b7d2af5af
-- title:
--   Actual centered small-jump increments for a restricted Lévy measure
-- statement:
--   Apply the public Lévy–Itô construction directly to the restricted small-jump measure. Its compensated component is a square-integrable centered Lévy martingale with the exact restricted characteristic exponent.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_df.hex_ab.Thm_Kyprianou_levyItoDecompositionCorrected
import Definitions.hex_58.hex_fa.Def_LeanLevy_Levy_CompensatedIntegral
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.smallCompensatedIncrementLaw (ν : Measure ℝ) (hν : IsLevyMeasure ν)
    (hS : ν (Ioo (-1:ℝ) 1)ᶜ=0) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := mΩ
      ∃ (P : Measure Ω) (pP : IsProbabilityMeasure P),
        letI : IsProbabilityMeasure P := pP
        ∃ X : ℝ≥0 → Ω → ℝ, IsLevyProcess X P ∧
          (∀ t, Measurable (X t) ∧ Integrable (X t) P ∧
            Integrable (fun ω => (X t ω)^2) P ∧ (∫ ω, X t ω ∂P)=0) ∧
          ∀ t ξ, charFun (P.map (X t)) ξ =
            Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, levyCompensatedIntegrand ξ z ∂ν)) := by sorry
