-- Prove2me | Theorems.hex_44.hex_49.Thm_StableMatchingBounds_average_geometricLogExpectation_eq_geometricBenchmarkC0
-- name    : StableMatchingBounds.average_geometricLogExpectation_eq_geometricBenchmarkC0
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:28:31.251781+00:00
-- url     : https://prove2.me/theorems/4449f61f-1bb8-51b5-a6a3-f82ba5957652
-- title:
--   Uniform-priority average equals the geometric benchmark
-- statement:
--   Let $g(u)$ be the geometric log expectation for priority $u$. Its mean under the uniform probability law on the unit interval is
--
--   $$
--   \int_{[0,1]}g(u)\,du=C_0.
--   $$
--
--   Here $C_0$ is the geometric benchmark defined by the formal series. The measure is Lebesgue measure restricted to $[0,1]$.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/GeometricBenchmark/Independent.lean#L377-L381
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma 3.10 (exact mean identity in the proof), PDF page 19, https://arxiv.org/pdf/2611.06604v1#page=19

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Notation
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent

open MeasureTheory ProbabilityTheory

open scoped ENNReal

open StableMatchingBounds

theorem StableMatchingBounds.average_geometricLogExpectation_eq_geometricBenchmarkC0 :
    ((volume : Measure ℝ).restrict (Set.Icc 0 1))[geometricLogExpectation] =
      geometricBenchmarkC0 := by sorry
