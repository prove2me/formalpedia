-- Prove2me | Theorems.hex_0d.hex_50.Thm_Renaud2019_Parisian_Bridges_levyGeneratorScalesTest
-- name    : Renaud2019.Parisian.Bridges.levyGeneratorScalesTest
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T04:03:42.281689+00:00
-- url     : https://prove2.me/theorems/0d5016de-4d99-59c6-88b9-db2b9927fead
-- title:
--   Levy generator scales test
-- statement:
--   The levy generator scales test step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.levyGeneratorScalesTest {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (f : ℝ → ℝ) (c y : ℝ) :
    L.generator (fun z => c*f z) y = c*L.generator f y := by sorry
