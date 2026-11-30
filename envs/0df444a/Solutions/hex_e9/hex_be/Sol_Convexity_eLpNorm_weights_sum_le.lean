-- Prove2me | solution 1 for Convexity.eLpNorm_weights_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:04:00.235061+00:00
-- url     : https://prove2.me/submissions/161a2707-9f49-4aae-b577-f06433ae37b6

import Definitions.hex_df.hex_14.Def_SourceProof_ece552740f3be33fc8a38d4a
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem solution {μ : Measure Ω} (w : StdSimplex ℝ ℕ)
    {h : ℕ → Ω → E} {B : ℝ≥0∞}
    (hB : ∀ m, sourceELpNorm (h m) 1 μ ≤ B) :
    sourceELpNorm (w.weights.sum fun m c ↦ c • h m) 1 μ ≤ B := by
  first
  | exact Prove2MeSourceProof.h_ece552740f3be33fc8a38d4a
  | apply Prove2MeSourceProof.h_ece552740f3be33fc8a38d4a <;> assumption
