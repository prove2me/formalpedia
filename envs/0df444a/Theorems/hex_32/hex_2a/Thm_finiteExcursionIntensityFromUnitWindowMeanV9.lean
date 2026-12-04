-- Prove2me | Theorems.hex_32.hex_2a.Thm_finiteExcursionIntensityFromUnitWindowMeanV9
-- name    : finiteExcursionIntensityFromUnitWindowMeanV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:38:02.847851+00:00
-- url     : https://prove2.me/theorems/322a7e4f-fe70-508b-bb60-c850fd34ff76
-- title:
--   The unit-window expected mark measure is sigma-finite on lifetime bands
-- statement:
--   A measurable unit-window point configuration defines an expected mark measure. If the truncated expectations are finite and no mark has zero or infinite lifetime, that expected measure is sigma-finite and ignores both excluded lifetime classes.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal
set_option autoImplicit false

theorem finiteExcursionIntensityFromUnitWindowMeanV9
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (Q : Measure Ω) (config : Ω → Measure (NNReal × E)) (hConfig : Measurable config)
    (ζ : E → WithTop NNReal) (hζ : Measurable ζ)
    (hBad : ∀ᵐ w ∂Q, config w (Ioc 0 1 ×ˢ {a | ζ a = ⊤ ∨ ζ a = 0}) = 0)
    (hMean : ∀ n : Nat, (∫⁻ w, config w
      (Ioc 0 1 ×ˢ {a | ((1/((n:NNReal)+1) : NNReal) : WithTop NNReal) ≤ ζ a ∧ ζ a ≠ ⊤}) ∂Q) ≠ ⊤) :
    ∃ ν : Measure E, SigmaFinite ν ∧ ν {a | ζ a = ⊤ ∨ ζ a = 0} = 0 ∧
      ∀ B : Set E, MeasurableSet B →
        ν B = (∫⁻ w, config w (Ioc 0 1 ×ˢ B) ∂Q) := by sorry
