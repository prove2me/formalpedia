-- Prove2me | Theorems.hex_44.hex_65.Thm_RefractedLevy2010_Bridges_levyIndependentSumAffine
-- name    : RefractedLevy2010.Bridges.levyIndependentSumAffine
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:18:44.721029+00:00
-- url     : https://prove2.me/theorems/4465f7ea-920b-5b96-bb31-397a6551e3d0
-- title:
--   Independently combine genuine Lévy processes with drift
-- statement:
--   Independently combine genuine Lévy processes with drift.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyIndependentSumAffine {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (a b c : ℝ) :
    IsLevyProcess (fun t (ω : Ω × Ω') => a*X t ω.1+b*Y t ω.2+c*(t:ℝ)) (P.prod Q)  := by sorry
