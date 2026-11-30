-- Prove2me | Theorems.hex_11.hex_49.Thm_AvramDividend_Classical_levy_compact_lower_tail_exceptional_sets
-- name    : AvramDividend.Classical.levy_compact_lower_tail_exceptional_sets
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:34:46.663427+00:00
-- url     : https://prove2.me/theorems/11499338-7e41-52af-857c-584a28494849
-- title:
--   Measurable vanishing-probability exceptional sets for compact Lévy lower bounds
-- statement:
--   Use a countable dense deterministic time schedule restricted to the horizon and augmented with the terminal time. The bad event is that some sampled value is below −n; it is measurable by adaptedness and decreases in n. The intersection of these bad events is empty because every original Lévy path is bounded below on the compact horizon. Finite-measure continuity from above gives vanishing probabilities. On the complement, all sampled values are at least −n; right continuity and density extend that bound to every time before the horizon, while the terminal value is included explicitly. This is the exceptional-event control needed for smooth logarithmic recovery of the driving Lévy process.
-- source:
--   AvramDividend.Classical.levy_path_bddBelow_finite_horizon (3bff0b3d-b21d-4639-8902-1ce473fce724); AvramDividend.Classical.chat05_cantor_rational_schedule_dense (9206d7f5-f3e0-4156-92df-0d82bb161d39).

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.MeasureSpace
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.levy_compact_lower_tail_exceptional_sets
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (T : ℝ≥0) :
    ∃ E : ℕ → Set Ω, (∀ n, MeasurableSet (E n)) ∧
      Antitone E ∧ Tendsto (fun n => P (E n)) atTop (𝓝 0) ∧
      (∀ n ω, ω ∉ E n → ∀ t : ℝ≥0, t ≤ T → -(n : ℝ) ≤ X.X t ω) := by sorry
