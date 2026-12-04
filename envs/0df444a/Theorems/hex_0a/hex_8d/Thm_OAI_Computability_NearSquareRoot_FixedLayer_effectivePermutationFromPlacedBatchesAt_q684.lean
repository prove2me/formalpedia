-- Prove2me | Theorems.hex_0a.hex_8d.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromPlacedBatchesAt_q684
-- name    : OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T04:57:10.680652+00:00
-- url     : https://prove2.me/theorems/0a8d6475-fcbc-56f5-820a-476e6e6ec830
-- title:
--   OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt_q684 (OpenAI intermediate lemma)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Computability.NearSquareRoot.uniformIntegerMultiplication`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The logarithmic exponent of integer multiplication on tapes (result family 379)*, OpenAI Math Release, November 24, 2026, result family 379, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt` of [lean/OAI/Computability/NearSquareRoot/SynchronizedPermutationSweepEffectivePlaced.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/SynchronizedPermutationSweepEffectivePlaced.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Computability.NearSquareRoot.FixedLayer`, with `open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking EffectiveBoundedTask FixedLayerTickets`, `open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep`, `open Benes.PackedBatchHeader (placedHeader placedHeader_poly)`, `open SynchronizedPermutationBudget (order)`):
--
--   ```lean
--   theorem effectivePermutationFromPlacedBatchesAt_q684 (D : P → ℕ) (eff : Computable D)
--       (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
--       (room : ∀ p i, 8*SynchronizedPermutationBudget.width (addressBits (n p i)) ≤ addressBits (n p i))
--       (arena clock tick : P → ℕ → ℕ) (fit : ∀ p i, n p i ≤ arena p (n p i))
--       (hc : ∀ p i, n p i ≤ clock p (n p i)) (C : P → ℕ)
--       (rate : ∀ p i, (order (addressBits (n p i)) ((box (n p i)).length/4)).length * tick p (n p i) ≤
--         C p*(clock p (n p i)+1))
--       (kernel : PlacedBatchFamily n h dir D hd arena tick) :
--       EffectiveImplementsAt n h dir hd arena clock .permutation
--   ```
--
--   **Definitions.** The statement is written with `OAI.Computability.NearSquareRoot.SynchronizedPermutationBudget.width` and `OAI.Computability.NearSquareRoot.SynchronizedLayers.Kind` (definitions bundle `OAIQ684N001` of this split); `OAI.Computability.NearSquareRoot.DigitPacking.addressBits` (definitions bundle `OAIQ684N002` of this split); `OAI.Computability.NearSquareRoot.FixedCandidate.Directory` and `OAI.Computability.NearSquareRoot.FixedCandidate.box` (definitions bundle `OAIQ684N008` of this split); `OAI.Computability.NearSquareRoot.SynchronizedPermutationBudget.order` (definitions bundle `OAIQ684N009` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.PlacedBatchFamily` (definitions bundle `OAIQ684N024` of this split); `OAI.Computability.NearSquareRoot.FixedLayer.EffectiveImplementsAt` (definitions bundle `OAIQ684N026` of this split).
--
--   **Used by.** The proofs of `OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684` and `OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationNativeProfile_q684` of this split import it.
-- source:
--   OpenAI, The logarithmic exponent of integer multiplication on tapes (result family 379), OpenAI Math Release, November 24, 2026, https://github.com/openai/math (result family 379; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-logarithmic-exponent-of-integer-multiplication-on-tapes-November-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/NearSquareRoot/SynchronizedPermutationSweepEffectivePlaced.lean (declaration OAI.Computability.NearSquareRoot.FixedLayer.effectivePermutationFromPlacedBatchesAt)

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.List.Range
import Mathlib.Data.List.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Preorder.Finite
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0e.hex_dc.Def_OAIQ684N026

section

attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
noncomputable section

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking EffectiveBoundedTask FixedLayerTickets
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open Benes.PackedBatchHeader (placedHeader placedHeader_poly)
open SynchronizedPermutationBudget (order)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : ∀ p, I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)

theorem effectivePermutationFromPlacedBatchesAt_q684 (D : P → ℕ) (eff : Computable D)
    (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
    (room : ∀ p i, 8*SynchronizedPermutationBudget.width (addressBits (n p i)) ≤ addressBits (n p i))
    (arena clock tick : P → ℕ → ℕ) (fit : ∀ p i, n p i ≤ arena p (n p i))
    (hc : ∀ p i, n p i ≤ clock p (n p i)) (C : P → ℕ)
    (rate : ∀ p i, (order (addressBits (n p i)) ((box (n p i)).length/4)).length * tick p (n p i) ≤
      C p*(clock p (n p i)+1))
    (kernel : PlacedBatchFamily n h dir D hd arena tick) :
    EffectiveImplementsAt n h dir hd arena clock .permutation := by
  sorry

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end
