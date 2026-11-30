-- Prove2me | solution 1 for Convexity.coeFn_sum_smul
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:03:59.565233+00:00
-- url     : https://prove2.me/submissions/4d9834c0-8f9c-4c03-910f-274290416125

import Definitions.hex_f5.hex_0b.Def_SourceProof_cb6125bdcc51d65caba836f2
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.LpSpace.Basic


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem solution {μ : Measure Ω} {p : ℝ≥0∞} (s : Finset ℕ) (c : ℕ → ℝ)
    {h : ℕ → Ω → E} (hmem : ∀ m, MemLp (h m) p μ) :
    ⇑(∑ m ∈ s, c m • (hmem m).toLp (h m)) =ᵐ[μ] ∑ m ∈ s, c m • h m := by
  first
  | exact Prove2MeSourceProof.h_cb6125bdcc51d65caba836f2
  | apply Prove2MeSourceProof.h_cb6125bdcc51d65caba836f2 <;> assumption
