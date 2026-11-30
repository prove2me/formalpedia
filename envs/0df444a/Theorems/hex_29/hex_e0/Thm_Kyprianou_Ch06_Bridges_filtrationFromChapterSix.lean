-- Prove2me | Theorems.hex_29.hex_e0.Thm_Kyprianou_Ch06_Bridges_filtrationFromChapterSix
-- name    : Kyprianou.Ch06.Bridges.filtrationFromChapterSix
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T11:42:24.673054+00:00
-- url     : https://prove2.me/theorems/29e01474-64b1-573b-8b50-3f7aadd4a036
-- title:
--   filtrationFromChapterSix
-- statement:
--   Package the Chapter 6 increasing sub-sigma-algebras into the Mathlib filtration and identify the two stopping-time predicates.
-- source:
--   Kyprianou (2006), Chapter 6, cross-chapter interface

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Mathlib.Probability.Process.Filtration
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.filtrationFromChapterSix
    {Ω : Type} [MeasurableSpace Ω] (F : NNReal → MeasurableSpace Ω)
    (hF : Kyprianou.Ch06.IsFiltration F) :
    ∃ G : Filtration NNReal (inferInstance : MeasurableSpace Ω),
      (∀ t, G t = F t) ∧
      (∀ T : Ω → WithTop NNReal, Kyprianou.Ch06.IsStopTime F T ↔ IsStoppingTime G T) := by
  sorry
