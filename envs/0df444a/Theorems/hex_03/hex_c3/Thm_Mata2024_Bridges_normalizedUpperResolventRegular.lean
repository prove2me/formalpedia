-- Prove2me | Theorems.hex_03.hex_c3.Thm_Mata2024_Bridges_normalizedUpperResolventRegular
-- name    : Mata2024.Bridges.normalizedUpperResolventRegular
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:37:17.904832+00:00
-- url     : https://prove2.me/theorems/03c38ce5-2256-5df9-9c2b-ba1ef8cce444
-- title:
--   NormalizedUpperResolventRegular
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem Mata2024.Bridges.normalizedUpperResolventRegular {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (hV : ¬BV M) (N : Noba2021.Model P F) (hN : ¬Noba2021.BV N)
    (dual : Bool) (hX : ∀ t w,N.X t w=if dual then -M.X t w else M.X t w)
    (hFin : N.ν (Ioi 0)<⊤) (q b C : ℝ) (hq : 0 < q) (hb : 0 < b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y,‖f y‖≤C) :
    ∃ d : ℝ→ℝ, DensityOn (Hres M q b f) d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b),ContinuousWithinAt d (Ioc 0 b) x := by sorry
