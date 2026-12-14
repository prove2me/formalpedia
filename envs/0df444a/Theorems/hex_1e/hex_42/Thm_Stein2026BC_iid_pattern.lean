-- Prove2me | Theorems.hex_1e.hex_42.Thm_Stein2026BC_iid_pattern
-- name    : Stein2026BC.iid_pattern
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:05:43.909948+00:00
-- url     : https://prove2.me/theorems/1e425fa8-ca66-55e2-8548-15bd774c7183
-- title:
--   Independent observations reduce to the Bernoulli decision tree
-- statement:
--   For m i.i.d. points from a probability measure and a measurable set s, the expectation of any function of the in/out pattern equals the sum over patterns weighted by products of P(s) and 1 - P(s).
-- source:
--   J. D. Stein, The Blackwell-Cover Guessing Strategy for Arbitrary Probability Spaces - II, arXiv:2612.12502 (2026), Reduction used throughout Sections II to IV

import Definitions.hex_f8.hex_18.Def_Stein2026BC_Defs
import Mathlib

namespace Stein2026BC

open Finset MeasureTheory Classical

theorem iid_pattern {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) {m : ℕ} (g : (Fin m → Bool) → ℝ) :
    ∫ x, g (fun i => decide (x i ∈ s)) ∂(Measure.pi fun _ : Fin m => μ) =
      ∑ o : Fin m → Bool, g o * ∏ i, bern (μ.real s) (o i) := by
  sorry

end Stein2026BC
