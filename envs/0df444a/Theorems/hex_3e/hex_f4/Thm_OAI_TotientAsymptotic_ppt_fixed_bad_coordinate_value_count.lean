-- Prove2me | Theorems.hex_3e.hex_f4.Thm_OAI_TotientAsymptotic_ppt_fixed_bad_coordinate_value_count
-- name    : OAI.TotientAsymptotic.ppt_fixed_bad_coordinate_value_count
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T22:36:27.101465+00:00
-- url     : https://prove2.me/theorems/3ef45750-45eb-44bd-b66f-6843c602e0c0
-- title:
--   OAI.TotientAsymptotic.ppt_fixed_bad_coordinate_value_count: intermediate lemma from OpenAI, An asymptotic formula for the number of totients (result family 024)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.TotientAsymptotic.coefficient_nonnegative`, `OAI.TotientAsymptotic.totient_asymptotic_formula`, `OAI.TotientAsymptotic.weighted_totient_asymptotic` and `OAI.TotientAsymptotic.weighted_totient_one_two`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *An asymptotic formula for the number of totients (result family 024)*, OpenAI Math Release, September 25, 2026, result family 24, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.TotientAsymptotic.ppt_fixed_bad_coordinate_value_count` of [lean/OAI/NumberTheory/TotientAsymptotic/PPTFixedCoordinateValueCount.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/TotientAsymptotic/PPTFixedCoordinateValueCount.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.TotientAsymptotic`, with `open scoped BigOperators Topology`, `open Filter`):
--
--   ```lean
--   theorem ppt_fixed_bad_coordinate_value_count (H : ℕ) :
--       ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
--         ∀ᶠ P : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
--         ∀ N : ℕ, N+3+H=m x → ∀ Q : Finset ℕ, ∀ n : ℕ→ℕ,
--         (∀ v∈Q, 0 < n v ∧ (n v).totient=v ∧
--           x^(1/4:ℝ) ≤ fordPrime (n v) 0 ∧ (v:ℝ) ≤ x ∧
--           N+3 ≤ (n v).primeFactorsList.length ∧
--           fordPrime (n v) (N+3) < fordPrime (n v) (N+2) ∧
--           2 < fordPrimeCoordinate (n v) (N+3) ∧
--           ∀ j < N+3,fordRowSum (N+3) (fordPrimeCoordinate (n v)) j ≤
--             xi x j*(if j=0 then B x else fordPrimeCoordinate (n v) j)) →
--         (∀ v∈Q,∃ j∈Finset.Icc 1 (m x-P),
--           primeDoubleLog (n v) j < (19/20:ℝ)*fordBandScale x j ∨
--             (21/20:ℝ)*fordBandScale x j < primeDoubleLog (n v) j) →
--         (Q.card:ℝ) ≤ C*(x/Real.log x)*G x (N+2)*Real.exp (-c*(P:ℝ))
--   ```
--
--   **Definitions.** The statement is written with `OAI.TotientAsymptotic.fordBandScale`, `OAI.TotientAsymptotic.fordPrime`, `OAI.TotientAsymptotic.fordPrimeCoordinate`, `OAI.TotientAsymptotic.fordRowSum`, `OAI.TotientAsymptotic.primeDoubleLog` and `OAI.TotientAsymptotic.xi` (definitions bundle `OAIQ233A000` of this split); `OAI.TotientAsymptotic.B`, `OAI.TotientAsymptotic.G` and `OAI.TotientAsymptotic.m` (the published bundle `Def_TotientAsymptotic`).
--
--   **Used by.** The proof of `OAI.TotientAsymptotic.extractedStructureInput` of this split imports it.
-- source:
--   OpenAI, An asymptotic formula for the number of totients (result family 024), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 24; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/An-asymptotic-formula-for-the-number-of-totients-September-25-2026/An-asymptotic-formula-for-the-number-of-totients-September-25-2026.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/NumberTheory/TotientAsymptotic/PPTFixedCoordinateValueCount.lean (declaration OAI.TotientAsymptotic.ppt_fixed_bad_coordinate_value_count)

import Batteries.Tactic.Lemma
import Mathlib
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Notation.Support
import Mathlib.Algebra.Order.Antidiag.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Order.Filter.ZeroAndBoundedAtFilter
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Bound
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.Compact
import Definitions.hex_19.hex_09.Def_TotientAsymptotic
import Definitions.hex_f5.hex_b2.Def_OAIQ233A000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open scoped BigOperators Topology
open Filter
namespace TotientAsymptotic

theorem ppt_fixed_bad_coordinate_value_count (H : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ N : ℕ, N+3+H=m x → ∀ Q : Finset ℕ, ∀ n : ℕ→ℕ,
      (∀ v∈Q, 0 < n v ∧ (n v).totient=v ∧
        x^(1/4:ℝ) ≤ fordPrime (n v) 0 ∧ (v:ℝ) ≤ x ∧
        N+3 ≤ (n v).primeFactorsList.length ∧
        fordPrime (n v) (N+3) < fordPrime (n v) (N+2) ∧
        2 < fordPrimeCoordinate (n v) (N+3) ∧
        ∀ j < N+3,fordRowSum (N+3) (fordPrimeCoordinate (n v)) j ≤
          xi x j*(if j=0 then B x else fordPrimeCoordinate (n v) j)) →
      (∀ v∈Q,∃ j∈Finset.Icc 1 (m x-P),
        primeDoubleLog (n v) j < (19/20:ℝ)*fordBandScale x j ∨
          (21/20:ℝ)*fordBandScale x j < primeDoubleLog (n v) j) →
      (Q.card:ℝ) ≤ C*(x/Real.log x)*G x (N+2)*Real.exp (-c*(P:ℝ)) := by
  sorry

end TotientAsymptotic

end

end OAI
end
