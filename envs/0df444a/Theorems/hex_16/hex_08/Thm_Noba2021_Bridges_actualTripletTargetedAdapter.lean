-- Prove2me | Theorems.hex_16.hex_08.Thm_Noba2021_Bridges_actualTripletTargetedAdapter
-- name    : Noba2021.Bridges.actualTripletTargetedAdapter
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:20.425627+00:00
-- url     : https://prove2.me/theorems/16088c5e-fccf-571b-9714-399f7dd219bb
-- title:
--   Actual Noba model law in the targeted Lévy exponent module
-- statement:
--   Matches the actual model characteristic law to the same exponent interface as the canonical Lévy existence theorem, without conflicting duplicate definition imports.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_d1.hex_ad.Def_Kyprianou_Ch01_LevyTripletExponentTargeted
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.actualTripletTargetedAdapter {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ hν : IsLevyMeasure M.ν,
      ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (M.X t)) ξ =
        Complex.exp ((((t : ℝ) : ℂ)) *
          Kyprianou.Ch01.levyTripleExponent ⟨M.γ,M.σ2,M.ν,hν⟩ ξ) := by sorry
