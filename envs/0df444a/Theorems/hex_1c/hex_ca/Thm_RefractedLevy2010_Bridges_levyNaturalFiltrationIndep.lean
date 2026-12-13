-- Prove2me | Theorems.hex_1c.hex_ca.Thm_RefractedLevy2010_Bridges_levyNaturalFiltrationIndep
-- name    : RefractedLevy2010.Bridges.levyNaturalFiltrationIndep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:21:10.687176+00:00
-- url     : https://prove2.me/theorems/1ccaad2c-e3b8-5957-a0b1-5383bde176a3
-- title:
--   A genuine Lévy increment is independent of its natural past filtration
-- statement:
--   A genuine Lévy increment is independent of its natural past filtration.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter RefractedLevy2010
open scoped NNReal
noncomputable section

theorem RefractedLevy2010.Bridges.levyNaturalFiltrationIndep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ a,Measurable (X a))
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (increment X s t) inferInstance)
      (Filtration.natural X (fun u => (hm u).stronglyMeasurable) s) P  := by sorry
