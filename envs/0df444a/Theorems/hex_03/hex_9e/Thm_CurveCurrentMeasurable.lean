-- Prove2me | Theorems.hex_03.hex_9e.Thm_CurveCurrentMeasurable
-- name    : CurveCurrentMeasurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:55:48.470936+00:00
-- url     : https://prove2.me/theorems/039e0c5d-411c-43e6-b567-3eb981181273
-- title:
--   Curve Current Measurable: Curve Current Measurable
-- statement:
--   The current `γ ↦ [[γ]](ω)` of a fixed metric `1`-form `ω` is measurable in `γ` (with `Θ(E)`
--   carrying the evaluation `σ`-algebra of `CurveMeasurableSpace`). This is the measurability fact
--   paper.tex line 1290 asserts without proof for the countable family `γ ↦ [[γ]](f,π)` feeding
--   `SLLNCurves`; `PSFamily.weakLength` does not itself supply it. The proof samples `γ` at the
--   uniform partition `s_i = i·γ.len/m` to build a Riemann sum `R m`, shows each `R m` is measurable
--   (from `CurveScaledEvalMeasurable`), shows `R m γ → [[γ]](ω)` (from `CurrentResolutionAdditive`,
--   `RestrictCurrentFormula`, and `CurrentChordEstimate` summed over the partition), and concludes by
--   `measurable_of_tendsto_metrizable`.
--
--   Source: https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CurveCurrentMeasurable.lean#L21-L158
-- source:
--   https://github.com/Inspectordaniel/metric-surgery-lean/blob/91c2fc65884c9b284fdc6ba4071aa63c12ded471/Tablet/CurveCurrentMeasurable.lean#L21-L158

import Definitions.hex_49.hex_e0.Def_Tablet_CurveScaledEvalMeasurable
import Definitions.hex_21.hex_ae.Def_Tablet_CurveCurrentBound
import Definitions.hex_1b.hex_4d.Def_Tablet_CurrentChordEstimate
import Definitions.hex_a2.hex_83.Def_Tablet_CurrentResolutionAdditive
import Definitions.hex_33.hex_5e.Def_Tablet_RestrictCurrentFormula
import Definitions.hex_02.hex_64.Def_Tablet_curveRestrict
import Definitions.hex_e1.hex_cf.Def_Tablet_curveCurrent
import Definitions.hex_8e.hex_d5.Def_Tablet_Form1
import Definitions.hex_fa.hex_31.Def_Tablet_CurveCurrentMeasurable
import Theorems.hex_dc.hex_63.Thm_CurrentChordEstimate
import Theorems.hex_38.hex_dd.Thm_CurrentResolutionAdditive
import Theorems.hex_32.hex_b2.Thm_CurveCurrentBound
import Theorems.hex_9d.hex_83.Thm_CurveScaledEvalMeasurable
import Theorems.hex_38.hex_4e.Thm_RestrictCurrentFormula

set_option autoImplicit false
open MeasureTheory Finset

theorem CurveCurrentMeasurable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (ω : Form1 E) : Measurable (fun g : Curve E => curveCurrent g ω) := by sorry
