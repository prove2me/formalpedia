-- Prove2me | Theorems.hex_3f.hex_79.Thm_RefractedLevy2010_Bridges_finitePoissonRegionSupport
-- name    : RefractedLevy2010.Bridges.finitePoissonRegionSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:43:36.992356+00:00
-- url     : https://prove2.me/theorems/3f7957ec-4e5e-548a-8202-da3b5d920a1e
-- title:
--   A finite underlying Poisson count has finite atomic support
-- statement:
--   A finite underlying Poisson count has finite atomic support.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.finitePoissonRegionSupport {Ω E : Type} [MeasurableSpace E] [MeasurableSingletonClass E]
    (K : ℕ → Ω → ℕ) (J : ℕ → ℕ → Ω → E) (ω : Ω) (A : Set E)
    (hA : MeasurableSet A) (hFin : poissonRandomMeasure K J ω A < ⊤) :
    ∃ S : Finset E, poissonRandomMeasure K J ω (A \ (S : Set E)) = 0  := by sorry
