-- Prove2me | Theorems.hex_22.hex_0e.Thm_Noba2021_Bridges_levyGridPositionLaw
-- name    : Noba2021.Bridges.levyGridPositionLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:37:33.33922+00:00
-- url     : https://prove2.me/theorems/220e8ee5-52b7-5554-b840-0b8d28deee25
-- title:
--   Same ordered finite-position laws for Lévy processes with the same marginals
-- statement:
--   Push both ordered independent increment laws through the same telescoping cumulative-sum map.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_c4.hex_09.Thm_Noba2021_Bridges_levyGridIncrementLaw
import Theorems.hex_71.hex_19.Thm_Noba2021_Bridges_gridRecoverFromIncrements
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.levyGridPositionLaw {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : ℝ≥0 → Ω → ℝ) (Y : ℝ≥0 → Ω' → ℝ)
    (hX : IsLevyProcess X P) (hY : IsLevyProcess Y Q)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t))
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (n : ℕ) (u : Fin (n+1) → ℝ≥0) (hu : Monotone u) (h0 : u 0=0) :
    P.map (fun ω i => X (u i) ω) = Q.map (fun ω i => Y (u i) ω) := by sorry
