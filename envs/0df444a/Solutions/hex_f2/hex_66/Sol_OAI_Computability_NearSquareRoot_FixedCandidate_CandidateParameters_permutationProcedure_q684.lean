-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:33.423774+00:00
-- url     : https://prove2.me/submissions/d71009c1-9ad0-420c-a120-f3f1be2f77c2

import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Ring.InjSurj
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
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.RE
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Flatten
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Indexes
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.NodupEquivFin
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
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Star
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Order.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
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
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.UniformOn
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.PowerBasis
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Zify
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_c1.hex_d1.Def_OAIQ684N029
import Theorems.hex_0a.hex_8d.Thm_OAI_Computability_NearSquareRoot_FixedLayer_effectivePermutationFromPlacedBatchesAt_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_CRTControlledBatches
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Allocating address space for synchronized switch stages

A batch contains a bounded number of blocks even when every block has width one. This
leaves enough unused positions for two guarded chunks and an aligned payload. A single
division of the block number computes its batch index.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled

theorem stageSchedule_length (batches stages : ℕ) :
    (stageSchedule batches stages).length = stages*batches := by
  induction stages with
  | zero => simp [stageSchedule]
  | succ n ih => simp [stageSchedule, List.range_succ, Nat.succ_mul]

open Benes

end Controlled

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Space and stage count for the global block-permutation slots

There are no external controls in a synchronized Fourier permutation slot.
Each batch budgets the actual other bits of its blocks, two guard chunks with
one leading spacer each, and disjoint high and low reserves for row headers
and packed payloads. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter Controlled

theorem pass_count {k d : ℕ} (hd : d ≤ k) (room : 8*width k ≤ k) :
    (passes d k).length ≤ (32*140^2)*(1+Nat.clog 2 (k+1))^2 := by
  have count := batch_count_le (j := 1) (g := width k) (by decide) (by unfold width; positivity) hd
    (by simpa using room)
  rw [passes,stageSchedule_length]
  calc
    _ ≤ (2*width k)*(16*1*width k) := Nat.mul_le_mul_left _ count
    _ = _ := by unfold width; ring

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateJointParameters
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Joint computed Fourier, interchange and reserve parameters -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Filter DigitPacking KernelPass.ComputableSyntax Controlled

theorem exterior_pr : Primrec exterior := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidateNativeFiles
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The midpoint rectangle and address-router files on the common arithmetic tuples -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters

open IntegerMultiplication Code Adic Strip Loom GeneratorSyntax CommonRegisters Controlled
open PositionProgram Filter

namespace NativeFiles

theorem rectangleFile_effective (r : NativeFiles) : GeneratorSyntax.Effective ltr r.rectangleFile :=
  r.effective.comp exponent_pr.to_comp

end NativeFiles
end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetPhysical
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Releasing a batched permutation layer

The physical loop takes the same chronological list of forward/backward switch stages
as the packed Beneš semantics. A single bound on pass workspace applies to every prefix,
while the clock pays for all pass descriptors and the final output copy. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open Filter IntegerMultiplication Code Space Benes

theorem order_count {k d : ℕ} (hd : d ≤ k) (room : 8*width k ≤ k) :
    (order k d).length ≤ 32*140^2*(1+Nat.clog 2 (k+1))^2 := by
  simpa only [order,batchOrder_length,passes,Controlled.stageSchedule_length] using pass_count hd room

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEmit
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitting the chronological sequence of batched half-stage descriptors -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace ShortFourier.BatchWord.PermDirectory

open IntegerMultiplication Code Staff Strip Carry SynchronizedPermutationBudget

private theorem width_program : Poly (fun u : Tally => tally (SynchronizedPermutationBudget.width u.length)) := by
  have K : Realizes regime List.length := by
    change Poly (fun u : Tally => tally u.length)
    simpa only [recover_tally] using (Code.Poly.identity (X := Tally))
  exact (Realizes.fix 140).times ((Realizes.fix 1).plus (Figure.of_spoken (K.plus (.fix 1))).short_log)

private theorem batches_program : Poly (fun u : Tally =>
    tally (batches (PermHeader.groups u).length u.length)) := by
  have D : Realizes regime (fun u => (PermHeader.groups u).length) := by
    change Poly (fun u => tally (PermHeader.groups u).length)
    simpa only [ruler,tally,List.map_const',id_eq] using PermHeader.groups_poly.compose (Easy.ruler Easy.identity).poly
  have C : Realizes regime (fun u => SynchronizedPermutationBudget.capacity u.length) :=
    Benes.FieldDirectory.capacity_poly
  simp only [batches,Controlled.batchCount,Nat.ceilDiv_eq_add_pred_div]
  exact ((D.plus C).minused (.fix 1)).dividing C

private theorem halves_poly : Poly halves :=
  Poly.app (Iter.poly_line.compose (Poly.maps _ ((Code.Poly.const false).pair Poly.identity)))
    (Iter.poly_line.rev.compose (Poly.maps _ ((Code.Poly.const true).pair Poly.identity)))

private theorem expand_poly : Poly expand := by
  let row (p : List Tally × HalfTicket) := polyPush id (p.2,p.1)
  have rowPoly : Poly row := (show Easy (fun p : List Tally × HalfTicket => (p.2,p.1)) by fun_prop).poly.compose
    (Poly.push default [] Poly.identity)
  have tab := (show Easy (fun q : List HalfTicket × List Tally => (q.2,q.1)) by fun_prop).poly.compose
    (Poly.push [] default rowPoly)
  exact tab.compose Easy.flatten.poly

theorem passOrder_poly : Poly passOrder :=
  ((width_program.compose halves_poly).pair (batches_program.compose Iter.poly_line)).compose expand_poly

private theorem lineup_tally (n : ℕ) : Iter.lineup (tally n) = (List.range n).map tally := by
  apply List.ext_getElem <;> simp [Iter.lineup]

/-- Exact tape order, including the backward traversal for the return half
of the Beneš network and every bounded batch within each half-stage. -/
theorem passOrder_tally (k : ℕ) :
    passOrder (tally k) = (order k ((CoprimeBox.box k).length/4)).map batchTicket := by
  simp only [passOrder,expand,halves,tally_length,PermHeader.groups_eq,List.length_ofFn,lineup_tally,
    order,Benes.batchOrder,Benes.executionOrder,List.map_append,List.flatMap_append,List.map_flatMap,
    List.flatMap_map,List.map_map,← List.map_reverse]
  rfl

theorem emitted_poly {H : Type} [Codec H] [Inhabited H] (key : Query × BatchTicket → H)
    (hk : Poly key) : Poly (emitted key) :=
  (Poly.identity.pair (Easy.snd.fstCompose.poly.compose passOrder_poly)).compose (Poly.push default default hk)

theorem emitted_eq {H : Type} (key : Query × BatchTicket → H) (dir : Bool) (k s : ℕ) :
    emitted key (dir,tally k,tally s) =
      (order k ((CoprimeBox.box k).length/4)).map (fun a => key ((dir,tally k,tally s),batchTicket a)) := by
  simp [emitted,polyPush,passOrder_tally,List.map_map,Function.comp_def]

theorem ticketQuery_easy : Easy ticketQuery := by unfold ticketQuery; fun_prop

end ShortFourier.BatchWord.PermDirectory

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit dimensions at a variable-reserve Fourier pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1200000
namespace Benes.PackedBatchHeader

open IntegerMultiplication Code Staff Strip Carry Controlled ShortFourier.BatchWord

theorem placedHeader_fixed (D : ℕ) : Poly (fun z : RowPass => placedHeader (tally D,z)) :=
  ((Code.Poly.const (tally D)).pair Code.Poly.identity).compose placedHeader_poly

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepTicket
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Building a permutation-pass directory directly from its indexed Fourier ticket -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking FixedLayerTickets
open ShortFourier.BatchWord SynchronizedPermutationBudget
open PermDirectory (Query BatchTicket batchTicket)

private theorem fitsOperand {I : Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i) {b : I → ℕ}
    (dom : Dom (fun i => addressBits (n i)) b) : ∃ A, ∀ i, b i ≤ A*(n i+1) := by
  obtain ⟨A,cap⟩ := setup_le_array dom
  refine ⟨A*192,fun i => ?_⟩
  have volume : 2^addressBits (n i) ≤ 192*(n i+1) :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((array_volume (hn i)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact (cap i).trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left A volume)

/-- Polynomial header generation executes in linear time and workspace in the
operand size, before the first scan of the coefficient list. Its output-size
bound also applies to every unconsumed directory suffix. -/
theorem preparePermutationTicket {I H : Type} [Codec H] [Inhabited H]
    (key : Query × BatchTicket → H) (hp : Poly key) (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
    (dir : I → Bool) (s : (i : I) → Fin (directedPlan (dir i,tally (addressBits (n i)))).length) :
    let t i := phaseStageTicket (addressBits (n i)) (dir i) (s i).val (s i).isLt
    let d i := passDirectory key (dir i) (addressBits (n i)) (s i).val
    (∃ A : ℕ, ∀ i, (d i).count ≤ A*(n i+1)) ∧ BoundedTask n n (send ∘ t) d := by
  intro t d
  let k i := addressBits (n i)
  let generate (t : Ticket) := PermDirectory.emitted key (PermDirectory.ticketQuery t)
  have pg : Poly generate := PermDirectory.ticketQuery_easy.poly.compose (PermDirectory.emitted_poly key hp)
  have render (i : I) : send (generate (t i)) = d i := by
    change send (PermDirectory.emitted key (dir i,tally (k i),tally (s i).val)) = _
    rw [PermDirectory.emitted_eq,← Task.forest_send,Task.forest_map]
    rfl
  have short : Dom k (fun i => size (t i)) :=
    ⟨1,10000000000,fun i => by simpa only [pow_one] using phaseStageTicket_size (k i) (dir i) (s i).val (s i).isLt⟩
  obtain ⟨B,large⟩ := fitsOperand n hn ((pg.length.map t).sub short)
  have cap (i : I) : (d i).count ≤ B*(n i+1) := by rw [← render]; exact large i
  obtain ⟨b,hb,run⟩ := pg.on short
  obtain ⟨C,Cb⟩ := fitsOperand n hn hb
  obtain ⟨D,Dt⟩ := fitsOperand n hn short
  refine ⟨⟨B,cap⟩,?_⟩
  have prep := (BoundedTask.of_time run).bound (time' := n) (space' := n) (C+1) (D+C+1)
    (fun i => by have := Cb i; rw [Nat.add_mul]; omega) (fun i => by
      have ht := Dt i
      have hc := Cb i
      change size (t i) + b i + 1 ≤ _
      simp only [Nat.add_mul,Nat.one_mul]
      omega)
  exact prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) render

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The raw Fourier permutation from one compiled batch kernel -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking
open ShortFourier.BatchWord SynchronizedLayers SynchronizedLayers.ScheduleProgram BoxFin PermutationSweep
open PermDirectory (Query BatchTicket batchTicket)
open SynchronizedPermutationBudget (order batches)

theorem recordForest {n : ℕ} (v : FixedCandidate.Array n) :
    Task.forest (fun a => send (Dusk.mark a)) (List.ofFn v) = send (records v) := by
  rw [← Task.forest_map,Task.forest_send,List.map_ofFn]
  rfl

theorem recordVolume {n : ℕ} (hn : 2 ≤ n) (v : FixedCandidate.Array n) :
    size (records v) ≤ 75000*(n+1) := by
  have h := framed_size hn v
  change size (tally n,records v) ≤ _ at h
  rw [size_prod] at h
  dsimp only at h
  omega

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal compiled switch controls and their action on every native Fourier record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Adic Code Strip Controlled Controlled.PermutationLayout BoxFin

/-- Run the generated mask on the fixed-row regime of the actual rectangular sweep. -/
theorem maskBits_has {X : Type} {r : Regime X} (a : X → ℕ) (ha : r.Has (tally ∘ a))
    (header : X → Staging) (h : r.Has header) :
    (fixedRowRegime r a ha).Has fun z => maskBits (header z.1,List.ofFn (Controlled.prefixBit z.2)) :=
  ((fixedRowGlobal a ha h).pair (fixedRowBits a ha)).thenDo maskBits_poly

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationUniversal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One Fourier switch domain for all widths, reserve parameters and array payloads -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Strip Controlled SynchronizedPermutationBudget
open SynchronizedLayers.ScheduleProgram ShortFourier.BatchWord

namespace PassPoint

theorem available {X : Type} (point : X → PassPoint) :
    (regime point).Has fun x => (point x).descriptor := Regime.self

end PassPoint
end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshFrontClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The clock of the width-dependent front XOR

The elementary pass is selected below the threshold needed for the interior
XOR. Above that threshold the native gate scans the dyadically extended prefix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode.FrontClock

open PhysicalWalsh ElementarySchedule

theorem clog_le (Q : ℕ) : (Nat.clog 2 (Q+1):ℝ) ≤ 3*(1+Real.log (2+Q)) := by
  have coef : 1+(Real.log 2)⁻¹ ≤ 3 := by
    have h := (inv_le_comm₀ (Real.log_pos (by norm_num : (1:ℝ)<2)) (by norm_num : (0:ℝ)<2)).mpr
      (show (2:ℝ)⁻¹ ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    linarith
  exact (RouterClock.clog_logWidth Q).trans
    (mul_le_mul_of_nonneg_right coef (zero_le_one.trans (RouterClock.one_le_logWidth _)))

end PhysicalWalshNode.FrontClock

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging the full directed word to the original operand length

The per-row bound includes padded record volume, the fixed selected exponent,
and any fixed power of the logarithm of the address width. The actual number
of rows consumes one more logarithm. The ceiling in the primitive sweep clocks
and the final copy of the operand frame are included.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer

open DigitPacking Filter ShortFourier.BatchWord PhysicalWalsh.Pieces

noncomputable section

private theorem budget_eq (B ρ : ℝ) (l n : ℕ) :
    integerBudget B 0 ρ l 0 n = B*volumeTerm ρ n*(logTerm (addressBits n))^l := by
  unfold integerBudget volumeTerm logTerm
  ring

private theorem one_le_logTerm (k : ℕ) : 1 ≤ logTerm k := by
  unfold logTerm
  linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) ≤ 2+k)]

private theorem volume_nonneg (ρ : ℝ) (n : ℕ) : 0 ≤ volumeTerm ρ n := by unfold volumeTerm; positivity

private theorem le_volume {ρ : ℝ} (hr : 0 ≤ ρ) {n : ℕ} (hn : 2 ≤ n) : (n : ℝ) ≤ volumeTerm ρ n := by
  have base : 1 ≤ (1+(addressBits n:ℝ))^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) (addressBits n)]) hr
  exact (show (n : ℝ) ≤ (capacity n:ℝ)*addressBits n by exact_mod_cast (packed_volume hn).1).trans
    (le_mul_of_one_le_right (by positivity) base)

theorem RowClock.add {ρ : ℝ} {f g : ℕ → ℕ} (hf : RowClock ρ f) (hg : RowClock ρ g) :
    RowClock ρ (fun n => f n + g n) := by
  obtain ⟨B,b,l,fa⟩ := hf
  obtain ⟨D,d,m,ga⟩ := hg
  refine ⟨B+D,add_nonneg b d,max l m,?_⟩
  filter_upwards [fa,ga] with n fn gn
  rw [budget_eq] at fn gn ⊢
  push_cast
  have h := one_le_logTerm (addressBits n)
  calc
    _ ≤ B*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) +
        D*volumeTerm ρ n*(logTerm (addressBits n))^(max l m) :=
      add_le_add (fn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _))
        (mul_nonneg b (volume_nonneg _ _)))) (gn.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ h (le_max_right _ _)) (mul_nonneg d (volume_nonneg _ _))))
    _ = _ := by ring

/-- A polynomial in the logarithm of the address width can count arbitrary
routing stages as well as scheduled Fourier rows. -/
theorem RowClock.mulCount {ρ D : ℝ} {clock count : ℕ → ℕ} (hc : RowClock ρ clock)
    (hD : 0 ≤ D) (d : ℕ)
    (countBound : ∀ᶠ n in atTop, (count n:ℝ) ≤ D*(1+Real.log (2+(addressBits n:ℝ)))^d) :
    RowClock ρ (fun n => count n * clock n) := by
  obtain ⟨B,b,l,ca⟩ := hc
  refine ⟨D*B,mul_nonneg hD b,d+l,?_⟩
  filter_upwards [countBound,ca] with n cn cl
  rw [budget_eq] at cl ⊢
  push_cast
  change (count n:ℝ) ≤ D*logTerm (addressBits n)^d at cn
  calc
    _ ≤ (D*logTerm (addressBits n)^d)*(B*volumeTerm ρ n*logTerm (addressBits n)^l) :=
      mul_le_mul cn cl (Nat.cast_nonneg _) (mul_nonneg hD (pow_nonneg (zero_le_one.trans (one_le_logTerm _)) _))
    _ = _ := by rw [pow_add]; ring

theorem RowClock.linear {ρ : ℝ} (hr : 0 ≤ ρ) : RowClock ρ id := by
  refine ⟨1,zero_le_one,0,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  simpa only [budget_eq,one_mul,pow_zero,mul_one,id_eq] using le_volume hr hn

end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetInput
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Charging actual permutation records and total row profiles to the input width -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open Filter IntegerMultiplication FixedCandidate DigitPacking FixedLayer

/-- Includes the leading sentinel allowance for each of the fixed-precision Gaussian records. -/
theorem gridVolume_le {n : ℕ} (hn : 2 ≤ n) : gridVolume n ≤ 73728*n := by
  have shape := array_volume hn
  calc
    gridVolume n ≤ (DigitPacking.capacity n+1)*(384*(addressBits n+1)) :=
      Nat.mul_le_mul (Nat.le_succ _) (by omega)
    _ = 384*((DigitPacking.capacity n+1)*(addressBits n+1)) := by ring
    _ ≤ 384*(192*n) := Nat.mul_le_mul_left _ shape
    _ = _ := by ring

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetNativeTick
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Full native batch charge for the position program and the table-selected mask -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget
open DigitPacking Controlled.PositionProgram

theorem le_gridVolume {n : ℕ} (hn : 2 ≤ n) : n ≤ gridVolume n :=
  (packed_volume hn).1.trans (Nat.mul_le_mul_left _ (by omega))

/-- The ceiling in both primitive rates and the fixed-`n` stage header fit
one address logarithm times the actual padded record volume. -/
theorem nativeTick_bound {ρ : ℝ} (hr : 0 ≤ ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ logs : ℕ, ∀ n, 2 ≤ n →
      (nativeTick ρ n:ℝ) ≤ C*gridVolume n*(1+(addressBits n:ℝ))^ρ*
        (1+Real.log (2+(addressBits n:ℝ)))^logs := by
  refine ⟨32,by norm_num,1,fun n hn => ?_⟩
  let k := addressBits n
  let V := gridVolume n
  let P := (1+(k:ℝ))^ρ
  let L := 1+Real.log (2+(k:ℝ))
  have volume : (n:ℝ) ≤ V := by exact_mod_cast le_gridVolume hn
  have oneL : 1 ≤ L := by
    unfold L
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2+k by linarith [Nat.cast_nonneg (α:=ℝ) k])]
  have log : 1+(Nat.clog 2 (k+1):ℝ) ≤ 4*L := by
    have := PhysicalWalshNode.FrontClock.clog_le k
    dsimp [L] at oneL ⊢
    linarith
  have Ppos : 0 ≤ P := by dsimp [P] <;> positivity
  have rate : positionRate ρ k = (1+(Nat.clog 2 (k+1):ℝ))*P := by
    unfold positionRate P
    push_cast
    rw [add_comm (k:ℝ) 1]
  have P_le : P ≤ positionRate ρ k := by
    rw [rate]
    exact le_mul_of_one_le_left Ppos (by simp)
  have row := row_factor_time k hr
  rw [add_comm (k:ℝ) 1] at row
  change (rowFactor k ρ:ℝ)+1 ≤ 4*P at row
  have price : (positionFactor ρ k:ℝ)+(rowFactor k ρ:ℝ)+1+1 ≤ 8*positionRate ρ k := by
    linarith only [positionFactor_time hr k,row,P_le]
  have both := mul_le_mul_of_nonneg_left price (Nat.cast_nonneg V)
  have logCost := mul_le_mul_of_nonneg_right log Ppos
  rw [←rate] at logCost
  have bound := mul_le_mul_of_nonneg_left logCost (show 0 ≤ 8*(V:ℝ) by positivity)
  change ((V*(positionFactor ρ k+rowFactor k ρ+1)+n:ℕ):ℝ) ≤ 32*(V:ℝ)*P*L^1
  push_cast
  rw [pow_one]
  calc
    _ ≤ (V:ℝ)*((positionFactor ρ k:ℝ)+(rowFactor k ρ:ℝ)+1+1) := by linarith
    _ ≤ (V:ℝ)*(8*positionRate ρ k) := both
    _ ≤ 32*(V:ℝ)*P*L := by linarith only [bound]

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepBeads
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Controlled.MaskRowCommand.rowInput_lookup _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unframed Fourier record arrays and the native binary-address cloth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking PermutationSweep
open PhysicalWalsh.PositionCloth
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream (easyAt)
open _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTStream (ties_le)
open _root_.OAI.Computability.NearSquareRoot.EffectiveBoundedTask (bare_count)

noncomputable section
section Bounded
variable {I : Type} {A : I → Type} (n : I → ℕ) (hn : ∀ i, 2 ≤ n i)
  (rank : (i : I) → Fin (2^addressBits (n i)) ≃ A i)

include hn in
theorem openBatchRows (v : (i : I) → A i → Record (addressBits (n i))) :
    BoundedTask n n (batchArray n rank v) (batchCloth n rank v) := by
  let r i : FixedCandidate.Array (n i) := v i ∘ rank i
  have run := easyAt n _ Dusk.tie_easy.mapping (fun i => records (r i)) 75000
    (fun i => recordVolume (hn i) (r i))
  apply run.conform (fun _ => rfl) (fun _ => rfl)
  · intro i
    exact (recordForest (r i)).symm
  · intro i
    exact (CRTStream.clothRows_encode n r i).symm

include hn in
theorem closeBatchRows (v : (i : I) → A i → Record (addressBits (n i))) :
    BoundedTask n n (batchCloth n rank v) (batchArray n rank v) := by
  let r i : FixedCandidate.Array (n i) := v i ∘ rank i
  have run := easyAt n _ easy_untie.mapping (fun i => (records (r i)).map Dusk.tie) 75000
    (fun i => (ties_le _).trans (recordVolume (hn i) (r i)))
  apply run.conform (fun _ => rfl) (fun _ => rfl)
  · intro i
    exact (CRTStream.clothRows_encode n r i).symm
  · intro i
    change send (((records (r i)).map Dusk.tie).map untie) = _
    rw [show ((records (r i)).map Dusk.tie).map untie = records (r i) by
      simp [FixedCandidate.records,Function.comp_def]]
    exact (recordForest (r i)).symm

private theorem parkBound {h b C : ℕ} (bound : h ≤ C*(b+1)) :
    h+b+1 ≤ (C+1)*(b+1) := by rw [Nat.add_mul,Nat.one_mul]; omega

end Bounded

section Effective
open EffectiveBoundedTask
variable {P : Type} [Primcodable P] {I : P → Type} {A : (p : P) → I p → Type}

/-- Both film conversions are fixed programs across the entire candidate family.
Only their rank interpretation and the complexity constants depend on the candidate. -/
theorem fromNativeBatchFamily (n : (p : P) → I p → ℕ) (hn : ∀ p i, 2 ≤ n p i)
    (rank : (p : P) → (i : I p) → Fin (2^addressBits (n p i)) ≃ A p i)
    (header : (p : P) → I p → Tree) (K : P → ℕ) (keySize : ∀ p i, (header p i).count ≤ K p*(n p i+1))
    (x y : (p : P) → (i : I p) → A p i → Record (addressBits (n p i)))
    (t s : (p : P) → I p → ℕ)
    (native : Family t s (fun p i => .fork (header p i) (batchCloth (n p) (rank p) (x p) i))
      (fun p => batchCloth (n p) (rank p) (y p))) :
    Family (fun p i => t p i+n p i) (fun p i => max (s p i) (n p i))
      (fun p i => .fork (header p i) (batchArray (n p) (rank p) (x p) i))
      (fun p => batchArray (n p) (rank p) (y p)) := by
  let nj (z : Sigma I) := n z.1 z.2
  let rj (z : Sigma I) := rank z.1 z.2
  have pre := Family.joint (P := P) (I := I) (t := n) (s := n)
    (u := fun p => batchArray (n p) (rank p) (x p)) (v := fun p => batchCloth (n p) (rank p) (x p))
    (openBatchRows nj (fun z => hn _ z.2) rj (fun z => x _ z.2))
  have post := Family.joint (P := P) (I := I) (t := n) (s := n)
    (u := fun p => batchCloth (n p) (rank p) (y p)) (v := fun p => batchArray (n p) (rank p) (y p))
    (closeBatchRows nj (fun z => hn _ z.2) rj (fun z => y _ z.2))
  have parked := CRTStream.familyBound (t' := n) (s' := n) (pre.right header)
    (fun p => K p+1) (fun p => K p+1)
    (fun p i => parkBound (keySize p i)) (fun p i => by simpa only [Nat.add_comm (n p i)] using parkBound (keySize p i))
  have grow p i := Nat.le_add_left (n p i) (t p i)
  have room p i := le_max_right (s p i) (n p i)
  exact (parked.mono grow room).sequence ((native.mono (fun p i => Nat.le_add_right ..)
    (fun p i => le_max_left ..)).sequence (post.mono grow room))

end Effective
end
end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationBudgetMask
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The complete control word in one fixed physical row -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace SynchronizedPermutationBudget

open IntegerMultiplication IntegerMultiplication.Packed Controlled

/-- All unused positions form part of the high prefix. A single fixed-row
header can therefore compute its full table mask before entering the guarded fields. -/
theorem BoxPasses.mask_layout {k D : ℕ} (budget : BoxPasses k D 2) (hk : 1 ≤ k)
    (a : ℕ) (selected : Finset (Fin ((CoprimeBox.box k).length / 4)))
    (sub : selected ⊆ members k a) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) (record : ℕ) :
    let c := ∑ i ∈ selected, (BoxFin.physicalWidth (box := CoprimeBox.box k) i - 1)
    let b := selected.card
    let chunk := (b+1)*guardWidth k
    let low := payloadBits D k
    let high := k-(2*chunk+low)
    payloadBits 2 k + c ≤ high ∧ PermutationLayout.maskWidth high b (guardWidth k) low = k ∧
      PhysicalWalsh.XorReserve.volume high (chunk+chunk) low record = 2^k*record ∧
      2*((chunk:ℝ)+1)^ρ ≤ rowFactor k ρ ∧ rowFactor k ρ ≤ 2^high ∧
      (3*cap b (guardWidth k-1) 0+1)*(32*b) ≤ 2^(Packed.width (guardWidth k-1) 0) := by
  have fit := selected_fits _ budget.width_bound budget.fits budget.reserves a selected sub
  dsimp only at fit ⊢
  have pos : 0 < guardWidth k := by unfold guardWidth; omega
  rw [PermutationLayout.maskWidth_eq _ _ _ _ pos, PhysicalWalsh.XorReserve.volume]
  let h := (selected.card+1)*guardWidth k
  change payloadBits 2 k + _ ≤ k-(2*h+payloadBits D k) ∧ k-(2*h+payloadBits D k)+2*h+payloadBits D k=k ∧
    2^(k-(2*h+payloadBits D k)+(h+h)+payloadBits D k)*record=2^k*record ∧ _
  have hfit : payloadBits 2 k + _ + h+h+payloadBits D k ≤ k := fit
  have hh : h ≤ k := by omega
  refine ⟨by omega, by omega, by congr 2; omega, row_rate hh h₀, ?_, sparse_of_fits hh⟩
  exact (row_factor_high hk h₁).trans (Nat.pow_le_pow_right (by decide) (by omega))

end SynchronizedPermutationBudget

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepPlace
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Execute a bit-position placement or its inverse from the shared physical header -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Controlled.PermutationLayout
open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Adic IntegerMultiplication.Loom
open IntegerMultiplication.Strip PositionProgram NearSquareRoot.Space

noncomputable section

/-- Polynomial-size header work fits the complete physical array even when
the header's own scale is a polynomial of the address width. -/
theorem ripeOfPolyScale {X : Type} (r : Regime X) (k V : X → ℕ)
    (small : Dom k r.scale) (area : ∀ x, 2^k x ≤ V x) :
    r.ripe (fun x => (V x : ℝ)) := by
  refine ⟨fun x => ?_,fun n => ?_⟩
  · change (1 : ℝ) ≤ (V x : ℝ)
    exact_mod_cast (show 1 ≤ V x from (Nat.one_le_pow _ _ (by decide)).trans (area x))
  · obtain ⟨d,c,h⟩ := (small.add (Dom.const k 1)).pow n
    obtain ⟨C,hC⟩ := polynomial_le_multiple_array_length d
    refine ⟨c*C,fun x => ?_⟩
    change (((r.scale x+1)^n : ℕ) : ℝ) ≤ ((c*C : ℕ) : ℝ)*(V x : ℝ)
    exact_mod_cast (show (r.scale x+1)^n ≤ (c*C)*V x from (h x).trans
      ((Nat.mul_le_mul_left c ((hC (k x)).trans (Nat.mul_le_mul_left C (area x)))).trans
        (Nat.mul_assoc ..).ge))

end
end Controlled.PermutationLayout

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepHas
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Supplying all guarded-mask parameters from the generated Fourier pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1600000
namespace Benes.PackedBatchHeader
open IntegerMultiplication Code Packed Strip Strip.Dims Controlled Staff Carry

variable {X : Type} {r : Regime X}

/-- The polynomial-time header suffices to generate the full extent and signs
read by the native physical mask, including the guard segment for an empty batch. -/
theorem geometryHas (k A H b B : X → ℕ) (head : X → Staging)
    (supply : r.Has fun x => (((tally (k x),tally (A x),tally (H x),tally (b x),tally (B x)), head x) : PlacedHeader)) :
    Realizes r k ∧ Realizes r A ∧ Realizes r H ∧ Realizes r b ∧ Realizes r B ∧
      Realizes r (extent H (fun _ => 0) b) ∧ (r.Has fun x => signs (H x) 0 (b x)) ∧ r.Has head := by
  have hk : Realizes r k := supply.ez (show Easy (fun s : PlacedHeader => s.1.1) by fun_prop)
  have hA : Realizes r A := supply.ez (show Easy (fun s : PlacedHeader => s.1.2.1) by fun_prop)
  have hH : Realizes r H := supply.ez (show Easy (fun s : PlacedHeader => s.1.2.2.1) by fun_prop)
  have hb : Realizes r b := supply.ez (show Easy (fun s : PlacedHeader => s.1.2.2.2.1) by fun_prop)
  have hB : Realizes r B := supply.ez (show Easy (fun s : PlacedHeader => s.1.2.2.2.2) by fun_prop)
  exact ⟨hk,hA,hH,hb,hB,(hb.plus (.fix 1)).times ((hH.plus (.fix 1)).plus (.fix 0)),
    Regime.Has.pair hH (Regime.Has.pair (Realizes.fix 0) hb),supply.ez Easy.snd⟩

end Benes.PackedBatchHeader

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationUniversalNative
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform physical batch sweep with the reserve degree selected after compilation -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Strip Adic Packed Loom Controlled BoxFin Space
open SynchronizedPermutationBudget ShortFourier.BatchWord Controlled.PositionProgram

private theorem layout (x : PassPoint) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    let chunk := (x.count+1)*guardWidth x.k
    2*((chunk:ℝ)+1)^ρ ≤ rowFactor x.k ρ ∧ rowFactor x.k ρ ≤ 2^x.high ∧
      (3*cap x.count (guardWidth x.k-1) 0+1)*(32*x.count) ≤ 2^Packed.width (guardWidth x.k-1) 0 := by
  let w := physicalWidth (box:=CoprimeBox.box x.k)
  let active := FieldDirectory.selectBlock x.k x.batch.val x.depth.val w
  let selected := Finset.univ.image active
  have c : selected.card=x.count := by
    rw [Finset.card_image_of_injective _ active.injective,Finset.card_univ,Fintype.card_fin]
    rfl
  have hk : 1 ≤ x.k := by have := x.budget.fits; unfold SynchronizedPermutationBudget.width at this; omega
  have H := x.budget.mask_layout hk x.batch.val selected
    (FieldDirectory.selectBlock_subset x.k x.batch.val x.depth.val w) h₀ h₁ 1
  dsimp only at H
  rw [c] at H
  exact ⟨H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2⟩

theorem sparse (x : PassPoint) :
    (3*cap x.count (guardWidth x.k-1) 0+1)*(32*x.count) ≤ 2^Packed.width (guardWidth x.k-1) 0 :=
  (layout x (ρ:=1) (by norm_num) (by norm_num)).2.2

theorem rate (x : PassPoint) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    2*Spindle.modes (fun _ : Unit => cap x.count (guardWidth x.k-1) 0) (τ:=ρ) () ≤ rowFactor x.k ρ := by
  have pos : 0<guardWidth x.k := by unfold guardWidth; omega
  simpa only [Spindle.modes,cap,Packed.width,Nat.add_zero,Nat.sub_add_cancel pos,Nat.cast_add,Nat.cast_one]
    using (layout x h₀ h₁).1

theorem factor_high (x : PassPoint) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ ≤ 1) :
    rowFactor x.k ρ ≤ 2^x.high := (layout x h₀ h₁).2.1

end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunData
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The native switch on an actual Fourier interpreter batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
noncomputable section
namespace FixedLayer
open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking ShortFourier.BatchWord
open Controlled.PositionProgram SynchronizedPermutationBudget
open Benes.PackedBatchHeader (PassPoint)

namespace PermutationBatch
variable {I : Type} {n : I → ℕ} {h : ∀ i, FixedCandidate.Directory (n i)} {dir : I → Bool}
  (z : PermutationBatch n h dir) (hd : ∀ i, 4 ≤ (box (n i)).length)
  {D : ℕ} (big : ∀ i, BoxPasses (addressBits (n i)) D 2)

theorem input_beads : PassPoint.beads (input z hd big) =
    batchCloth (fun z : PermutationBatch n h dir => n z.1.val.instanceIndex)
      (fun z => rank z hd) (fun z => current z hd) z := rfl

theorem move_beads : PassPoint.beads (PassPoint.move (input z hd big)) =
    batchCloth (fun z : PermutationBatch n h dir => n z.1.val.instanceIndex)
      (fun z => rank z hd) (fun z => after z hd) z := rfl

theorem volume_le_grid : (point z hd big).volumeB ≤ gridVolume (n z.1.val.instanceIndex) := by
  apply Nat.mul_le_mul_left
  unfold componentBits
  change 2*(96*addressBits _ + 4 + 1) ≤ 384*addressBits _ + 23
  omega

end PermutationBatch

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPointFinite
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource maxima at a fixed physical switch width and reserve -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code FixedPoint SynchronizedPermutationBudget SynchronizedLayers.ScheduleProgram
open ShortFourier.BatchWord

attribute [local instance] OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.instFintypeFiber
theorem le_maximumAt (f : Input → ℕ) (x : Input) : f x ≤ maximumAt x.1.k x.1.D f :=
  Finset.le_sup (f := fun z : Fiber x.1.k x.1.D => f z.val) (Finset.mem_univ ⟨x,rfl,rfl⟩)

end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_InterchangeROMAddressAffineEstimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pricing an affine mask bank on a native interchange stream -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace AffineAddress

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
  IntegerMultiplication.Strip.Dims IntegerMultiplication.Port IntegerMultiplication.Loom
  IntegerMultiplication.Adic InterchangeROMAddress InterchangeAffineMask InterchangeROMColors

theorem forest_member_count {T : Type} (f : T → Tree) (s : List T) (a : T) (h : a ∈ s) :
    (f a).count ≤ (Task.forest f s).count := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons x s ih =>
    rw [Task.forest_cons,Tree.count]
    rcases List.mem_cons.mp h with rfl | hx
    · omega
    · have := ih hx
      omega

end AffineAddress

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepFootprint
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Size of each compiled header in the live Fourier permutation directory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer.PermutationBatch

open IntegerMultiplication Code FixedCandidate FixedPoint DigitPacking ShortFourier.BatchWord

/-- The same linear bound applies to every actual header and array ordering
encountered during the sweep. Its constant may depend on the reserve exponent. -/
theorem descriptor_size {I : Type} (n : I → ℕ) (h : ∀ i, Directory (n i)) (dir : I → Bool)
    (hn : ∀ i, 2 ≤ n i) (D : ℕ) :
    ∃ C, ∀ z : PermutationBatch n h dir, size (descriptor z D) ≤ C*(n z.1.val.instanceIndex+1) := by
  let J := PermutationRow n h dir
  let ix (e : J) := e.val.instanceIndex
  let key (q : Benes.PackedBatchHeader.RowPass) := Benes.PackedBatchHeader.placedHeader (tally D,q)
  obtain ⟨⟨C,cap⟩,_⟩ := preparePermutationTicket key (Benes.PackedBatchHeader.placedHeader_fixed D)
    (fun e : J => n (ix e)) (fun e => hn (ix e)) (fun e => dir (ix e)) (fun e => e.val.position)
  refine ⟨C,fun z => ?_⟩
  have bound := AffineAddress.forest_member_count (fun a => send (key (z.1.key,PermDirectory.batchTicket a)))
    _ z.2.1.val z.2.1.property
  exact bound.trans (cap z.1)

end FixedLayer.PermutationBatch

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunDataEffective
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective raw Fourier batches with measured time and workspace -/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code FixedCandidate FixedPoint Space DigitPacking EffectiveBoundedTask
open SynchronizedPermutationBudget Controlled.PositionProgram
open Benes.PackedBatchHeader (PassPoint)

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : (p : P) → I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : (p : P) → I p → Bool)
  (D : P → ℕ) (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
  (big : ∀ p i, BoxPasses (addressBits (n p i)) (D p) 2)

include hn in
/-- Use the actual native command and retain its measured budget on every
tuple. The fixed input and output conversions account for one operand scan. -/
theorem placedBatchFromMeasurements
    (t s : (p : P) → NativePass (D p) → ℕ) (native : NativeMeasured D t s)
    (tick arena : P → ℕ → ℕ) (ct cs : P → ℕ)
    (ht : ∀ p (z : BatchState n h dir p), let N := n p z.1.val.instanceIndex
      t p (BatchState.sample n h dir D hd big z)+N+1 ≤ ct p*(tick p N+1))
    (hs : ∀ p (z : BatchState n h dir p), let N := n p z.1.val.instanceIndex
      max (s p (BatchState.sample n h dir D hd big z)) N+1 ≤ cs p*(arena p N+1)) :
    PlacedBatchFamily n h dir D hd arena tick := by
  let Z := BatchState n h dir
  let N p (z : Z p) := n p z.1.val.instanceIndex
  let rank p (z : Z p) := z.rank (hd p)
  let pick p (z : Z p) := BatchState.sample n h dir D hd big z
  let header p (z : Z p) := send (z.descriptor (D p))
  let x p (z : Z p) := z.current (hd p)
  let y p (z : Z p) := z.after (hd p)
  choose K hK using fun p => PermutationBatch.descriptor_size (n p) (h p) (dir p) (hn p) (D p)
  have inner : Family (fun p z => t p (pick p z)) (fun p z => s p (pick p z))
      (fun p z => .fork (header p z) (batchCloth (N p) (rank p) (x p) z))
      (fun p => batchCloth (N p) (rank p) (y p)) := by
    apply (native.on pick).conform (fun _ _ => rfl) (fun _ _ => rfl)
    · intro p z
      exact congrArg (Tree.fork (header p z)) (PermutationBatch.input_beads z (hd p) (big p))
    · exact fun p z => PermutationBatch.move_beads z (hd p) (big p)
  have raw := fromNativeBatchFamily N (fun p z => hn p z.1.val.instanceIndex) rank header K hK x y _ _ inner
  exact CRTStream.familyBound (t' := fun p z => tick p (N p z)) (s' := fun p z => arena p (N p z))
    raw ct cs ht hs

theorem le_passMaximum {D N : ℕ} (m : NativePass D → ℕ) (u : NativePass D)
    (hk : u.val.1.k = addressBits N) : m u ≤ passMaximum m N := by
  have hi := PassPoint.le_maximumAt (extend m) u.val
  simpa only [passMaximum,hk,u.property,extend,dite_eq_left,Subtype.coe_eta] using hi

private theorem overhead {a N v C : ℕ} (bound : a ≤ C*(v+1)) (size : N ≤ v) :
    a+N+1 ≤ (C+1)*(v+1) := by rw [Nat.add_mul,Nat.one_mul]; omega

include hn in
/-- Choose width-only time and workspace profiles for every generated candidate.
Good widths attain the native clock and original-input workspace. Other widths
use the actual finite maxima of the supplied program's time and workspace. -/
theorem placedBatchProfiles (η : P → ℝ) (good : P → ℕ → Prop)
    (t s : (p : P) → NativePass (D p) → ℕ) (native : NativeMeasured D t s)
    (T S : P → ℕ)
    (ht : ∀ p (z : BatchState n h dir p), good p (n p z.1.val.instanceIndex) →
      let u := BatchState.sample n h dir D hd big z
      t p u ≤ T p*(nativeWork (η p) u.val.1+1))
    (hs : ∀ p (z : BatchState n h dir p), good p (n p z.1.val.instanceIndex) →
      let u := BatchState.sample n h dir D hd big z
      s p u ≤ S p*(u.val.1.volumeB+1)) :
    ∃ tick arena : P → ℕ → ℕ, PlacedBatchFamily n h dir D hd arena tick ∧
      (∀ p N, N ≤ arena p N) ∧
      ∀ p N, good p N → tick p N = nativeTick (η p) N ∧ arena p N = N := by
  classical
  let tick p N := if good p N then nativeTick (η p) N else passMaximum (t p) N+N
  let arena p N := if good p N then N else max (passMaximum (s p) N) N
  refine ⟨tick,arena,?_,?_,?_⟩
  · apply placedBatchFromMeasurements n h dir D hd hn big t s native tick arena (fun p => T p+1)
      (fun p => S p*73729+1)
    · intro p z
      let N := n p z.1.val.instanceIndex
      let u := BatchState.sample n h dir D hd big z
      change t p u+N+1 ≤ (T p+1)*(tick p N+1)
      by_cases ok : good p N
      · rw [show tick p N = nativeTick (η p) N by simp [tick,ok]]
        have price : nativeWork (η p) u.val.1 ≤ nativeTick (η p) N :=
          (Nat.mul_le_mul_right _ (PermutationBatch.volume_le_grid z (hd p) (big p))).trans
            (Nat.le_add_right ..)
        exact overhead ((ht p z ok).trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ price)))
          (Nat.le_add_left ..)
      · rw [show tick p N = passMaximum (t p) N+N by simp [tick,ok]]
        have cap := le_passMaximum (t p) u (N := N) rfl
        exact (by omega : t p u+N+1 ≤ passMaximum (t p) N+N+1).trans
          (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · intro p z
      let N := n p z.1.val.instanceIndex
      let u := BatchState.sample n h dir D hd big z
      change max (s p u) N+1 ≤ (S p*73729+1)*(arena p N+1)
      by_cases ok : good p N
      · rw [show arena p N = N by simp [arena,ok]]
        have vol := (PermutationBatch.volume_le_grid z (hd p) (big p)).trans
          (gridVolume_le (hn p z.1.val.instanceIndex))
        change u.val.1.volumeB ≤ 73728*N at vol
        have size : u.val.1.volumeB+1 ≤ 73729*(N+1) := by omega
        have bound := (hs p z ok).trans (Nat.mul_le_mul_left (S p) size)
        rw [← Nat.mul_assoc] at bound
        change s p u ≤ S p*73729*(N+1) at bound
        exact (Nat.succ_le_succ (max_le (Nat.le_add_right (s p u) N) (Nat.le_add_left N (s p u)))).trans
          (overhead bound (N := N) le_rfl)
      · rw [show arena p N = max (passMaximum (s p) N) N by simp [arena,ok]]
        have cap := le_passMaximum (s p) u (N := N) rfl
        exact (Nat.succ_le_succ (max_le_max_right N cap)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · intro p N
    by_cases ok : good p N <;> simp [arena,ok]
  · intro p N ok
    simp [tick,arena,ok]

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedPhysicalKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical recursive Walsh execution for the selected literal templates

The arity, bank width, rounded update and recursive-call saving in the tape
bound all refer to the same parsed template. The arithmetic correctness
cutoff is computed from the actual code file.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPass.ComputableSyntax

open PhysicalWalshNode PhysicalWalsh.Pieces

theorem midpoint_bounds (j : ℕ) : 1/2 < Generator.midExponent j ∧ Generator.midExponent j ≤ 1 := by
  constructor
  ·
    unfold Generator.midExponent
    have h : 0 < 1/(2*((j:ℝ)+2)) := by positivity
    linarith
  ·
    unfold Generator.midExponent
    have h : 1/(2*((j:ℝ)+2)) ≤ 1/2 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α:=ℝ) j]
    linarith

end KernelPass.ComputableSyntax

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationSweepEffectiveChoice
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Literal position tables and control vectors for the emitted Fourier batch -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Adic Strip Loom FixedPoint Controlled
open Controlled.PermutationLayout Space PositionProgram

noncomputable section

theorem placementHas {X : Type} (point : X → PassPoint) :
    ((regime point).Has fun x => Reflections.table (point x).placement.route) ∧
    ((regime point).Has fun x => Reflections.table (point x).placement.route.symm) :=
  relocationTables (fun x => (point x).placement.route) (fun x => (point x).descriptor) (available point)
    (fun key => key.2.1) (Easy.snd.compose Easy.fst) (fun x => (point x).placement.tables)

theorem flagHas {X : Type} (point : X → PassPoint)
    (high : (regime point).Has fun x => tally (point x).high) :
    (fixedRowRegime (regime point) (fun x => (point x).high) high).Has
      (fun z => List.ofFn ((point z.1).placement.flag z.2)) := by
  have ready : (regime point).Has (fun x => (point x).descriptor.2) :=
    (available point).ez (show Easy (fun key : PlacedHeader => key.2) from Easy.snd)
  let rr := fixedRowRegime (regime point) (fun x => (point x).high) high
  have h := maskBits_has (fun x => (point x).high) high (fun x => (point x).descriptor.2) ready
  apply (congrArg (fun f => rr.Has f) (funext fun z => (point z.1).placement.vector z.2)).mp h

private theorem stripe_width {a k : ℕ} (e : a = k) {U : Type} (u : Series U) (f : Block 2 k → U → Bead) :
    stripe (line 2 a) (fun z => strip u (f (castWord e z))) = stripe (line 2 k) (fun z => strip u (f z)) := by
  subst k
  rfl

theorem initialBeads (s : Input) : cloth charts grain nativePayload s = beads s :=
  stripe_width s.1.placement.width (grain s) (fun a => Dusk.stock (s.2 (s.1.rank a)))

theorem finalBeads (s : Input) :
    cloth charts grain (fun s a => nativePayload s (naturalStage s.1.placement.route s.1.placement.flag a)) s =
      beads (move s) := by
  refine Eq.trans ?_ (stripe_width s.1.placement.width (grain s)
    (fun a => Dusk.stock (s.2 (s.1.network.symm (s.1.rank a)))))
  apply congrArg (stripe _)
  funext a
  exact congrArg (fun addr => strip (grain s) (Dusk.stock (s.2 addr))) (s.1.placement.address a)

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedPermutationPassProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A single emitted batch program for both unrestricted and fast executions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Benes.PackedBatchHeader.PassPoint
open IntegerMultiplication Code Adic Strip Loom Packed FixedPoint Controlled Controlled.PermutationLayout
open Space PositionProgram SynchronizedPermutationBudget EffectiveBoundedTask

noncomputable section
set_option maxHeartbeats 500000

/-- The source template works for all choices of the three reserve parameters,
including choices too small for the target complexity. A single degree, fixed
before the choices of either relocation reserve or the low mask reserve,
suffices for the sharp resource bounds on the very same command. -/
theorem compile :
    ∃ (pre post : Cmd) (mid : Controlled.Effective.Template), ∀ (rect : Cmd) (ρ : ℝ),
      0 ≤ ρ → ρ ≤ 1 → Controlled.Effective.rectContract rect ρ →
      (∀ a b, ∃ time space : Input → ℕ,
        Runs (Controlled.Effective.BatchCmd.compile pre post mid a b rect) time space source result) ∧
      ∃ d : ℕ, ∀ a b, d ≤ a → d ≤ b → ⌈ρ⌉₊+2 ≤ b →
        ∀ {Y : Type} (pick : Y → Input), (∀ y, d ≤ (pick y).1.D) →
          Runs (Controlled.Effective.BatchCmd.compile pre post mid a b rect)
            (fun y => charge ρ (pick y).1) (fun y => (pick y).1.volumeB) (source ∘ pick) (result ∘ pick) := by
  let point := fun s : Input => s.1
  let r := regime point
  let A := fun s : Input => s.1.high
  let G := fun s : Input => guardWidth s.1.k
  let i := fun s : Input => s.1.count
  let B := fun s : Input => s.1.suffix
  have supplied : r.Has (fun x =>
      ((tally (point x).k,tally (A x),tally (G x-1),tally (i x),tally (B x)),
        (point x).descriptor.2) : Input → PlacedHeader) := by
    convert available point using 1
    all_goals try with_reducible_and_instances rfl
    funext x
    exact (congrArg (fun y : PlacedHeader => (y.1,(point x).descriptor.2)) (geometry (point x))).symm
  obtain ⟨_,hA,_,_,hB,hc,shape,_⟩ := geometryHas (fun s => s.1.k) A (fun s => G s-1) i B
    (fun s => s.1.descriptor.2) supplied
  have vol (s : Input) : 2^s.1.nativeWidth*(grain s).count = volumeB s.1 := by
    simp [s.1.placement.width,grain,volumeB]
  have ripe : r.ripe (fun s => ((2^s.1.nativeWidth*(grain s).count : ℕ) : ℝ)) := by
    simp only [vol]
    apply ripeOfPolyScale r (fun s => s.1.k) (fun s => volumeB s.1) (Dom.base _)
    intro s
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (Nat.succ_pos _))
  have pos (s : Input) : 0 < (grain s).count := by simp [grain]
  obtain ⟨tab,inv⟩ := placementHas point
  obtain ⟨pre,post,mid,program⟩ := compiledNaturalBatch A G i B hA hB hc shape (fun s => s.1.sparse)
    (fun s => s.1.placement.route) (fun s => s.1.placement.flag) (flagHas point hA) tab inv
    grain pos nativePayload ripe
  refine ⟨pre,post,mid,fun rect ρ lo hi leaf => ?_⟩
  obtain ⟨total,d,fast⟩ := program rect ρ lo leaf
  have initial (s : Input) : together r.header (cloth charts grain nativePayload) s = source s :=
    congrArg (Tree.fork (send s.1.descriptor)) (initialBeads s)
  have final_ (s : Input) :
      cloth charts grain (fun s a => nativePayload s (naturalStage s.1.placement.route s.1.placement.flag a)) s = result s :=
    finalBeads s
  constructor
  · intro a b
    obtain ⟨T,S,run⟩ := total a b
    refine ⟨T,S,?_⟩
    rw [← funext initial,← funext final_]
    exact run
  · refine ⟨d,?_⟩
    intro a b goodA goodB room Y pick enough
    have run := fast a b goodA goodB room pick (fun y => (pick y).1.k) (fun y => rowFactor (pick y).1.k ρ)
      (fun _ => le_rfl) (fun y => Nat.mul_le_mul_right _ (enough y)) (fun y => (pick y).1.rate lo hi)
      (fun y => (pick y).1.factor_high lo hi)
    obtain ⟨C,h⟩ := run
    refine ⟨C,fun y env decks base cap => ?_⟩
    have proof := h y env decks base cap
    change BoundedFits env _ (pile 0 (together r.header (cloth charts grain nativePayload) (pick y)) decks)
      (pile 0 (cloth charts grain (fun s a => nativePayload s (naturalStage s.1.placement.route s.1.placement.flag a)) (pick y)) decks)
      (C*((2^(pick y).1.nativeWidth*(grain (pick y)).count)*
        (positionFactor ρ (pick y).1.nativeWidth+rowFactor (pick y).1.k ρ+1)+1))
      (base+C*(2^(pick y).1.nativeWidth*(grain (pick y)).count+1))
      (C*(2^(pick y).1.nativeWidth*(grain (pick y)).count+1)) at proof
    rw [initial,final_,vol,(pick y).1.placement.width] at proof
    exact proof

end
end Benes.PackedBatchHeader.PassPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedCandidatePermutationMeasurements
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The emitted permutation code on every arithmetic candidate -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters
open KernelPass.ComputableSyntax
open IntegerMultiplication Code Filter FixedLayer GeneratorSyntax CommonRegisters
open Benes.PackedBatchHeader EffectiveBoundedTask

private theorem often (d : ℕ → ℕ) (j : ℕ) : EventuallyReserves j (reserves d) := by
  filter_upwards [eventually_ge_atTop (d j)] with a ha
  filter_upwards [eventually_ge_atTop (max (d j) (⌈Generator.midExponent j⌉₊+2))] with b hb
  filter_upwards [eventually_ge_atTop (d j)] with D hD
  exact ⟨ha,(le_max_left ..).trans hb,(le_max_right ..).trans hb,hD⟩

/-- Instantiate the concrete sparse-mask and position-router source with the
selected midpoint rectangle. The finite register bound is common to every
generated command across all four tuple components. -/
theorem permutationMeasurements (files : NativeFiles) : Nonempty PermutationMeasurements := by
  classical
  obtain ⟨pre,post,mid,compiled⟩ := PassPoint.compile
  let cook := Controlled.Effective.BatchCmd.compile pre post mid
  let cmd p := cook (positionLow p) (positionHigh p) (files.rectangleFile p)
  have law j := compiled (files.rectangle j) (Generator.midExponent j) (by linarith [(midpoint_bounds j).1])
    (midpoint_bounds j).2 (files.contract j)
  choose d fast using fun j => (law j).2
  choose T S slow using fun p => (law (exponent p)).1 (positionLow p) (positionHigh p)
  let price (p : Guess) (x : NativePass (exterior p)) :=
    if reserves d p then nativeWork (Generator.midExponent (exponent p)) x.val.1 else T p x.val
  let cells (p : Guess) (x : NativePass (exterior p)) :=
    if reserves d p then x.val.1.volumeB else S p x.val
  obtain ⟨R,rpos,register⟩ := Controlled.Effective.BatchCmd.within pre post mid files.registers
  refine ⟨⟨reserves d,often d,price,cells,?_,?_⟩⟩
  · refine ⟨cmd,R,Controlled.Effective.BatchCmd.effective pre post mid
      positionLow_pr.to_comp positionHigh_pr.to_comp files.rectangleFile_effective,rpos,fun p =>
      ⟨register _ _ _ (files.within (exponent p)),?_⟩⟩
    by_cases h : reserves d p
    · have doFast := fast (exponent p) (positionLow p) (positionHigh p) h.1 h.2.1 h.2.2.1
        (fun x : NativePass (exterior p) => x.val) (fun x => x.property.symm ▸ h.2.2.2)
      simpa only [price,cells,ite_eq_left h,cmd,cook,NativeFiles.rectangleFile,PassPoint.charge,nativeWork,Function.comp_def] using doFast
    · simpa only [price,cells,ite_eq_right h,cmd,cook,NativeFiles.rectangleFile,Function.comp_def] using (slow p).on (fun x : NativePass (exterior p) => x.val)
  · intro p hp x
    simp [price,cells,hp]

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationTickClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The single native Fourier permutation pass at its selected exponent -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open DigitPacking Filter
open SynchronizedPermutationBudget (gridVolume gridVolume_le nativeTick nativeTick_bound)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (budget_eq)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (volumeTerm)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (logTerm)
open _root_.OAI.Computability.NearSquareRoot.FixedLayer (one_le_logTerm)

/-- The physical address permutation and sparse switch together have the
selected row exponent, with their operand frame and address logarithms included. -/
theorem nativeTick_rowClock {η : ℝ} (hr : 0 ≤ η) : RowClock η (nativeTick η) := by
  obtain ⟨C,hC,d,cost⟩ := nativeTick_bound hr
  refine ⟨C*73728,by positivity,d,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have vol : (gridVolume n : ℝ) ≤ 73728*((capacity n : ℝ)*addressBits n) := by
    exact_mod_cast (gridVolume_le hn).trans (Nat.mul_le_mul_left 73728 (packed_volume hn).1)
  have lg : 0 ≤ (logTerm (addressBits n))^d := pow_nonneg (zero_le_one.trans (one_le_logTerm _)) _
  rw [budget_eq]
  calc
    _ ≤ C*gridVolume n*(1+(addressBits n:ℝ))^η * (logTerm (addressBits n))^d := cost n hn
    _ ≤ C*(73728*((capacity n:ℝ)*addressBits n))*(1+(addressBits n:ℝ))^η * (logTerm (addressBits n))^d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vol hC) (by positivity)) lg
    _ = _ := by unfold volumeTerm; ring

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunOrderClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Same-exponent row clock for the effective Fourier batch schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open Filter FixedCandidate DigitPacking SynchronizedPermutationBudget

theorem permProfile_rate (tick arena : ℕ → ℕ) {N : ℕ} (valid : Directory N)
    (room : 8*SynchronizedPermutationBudget.width (addressBits N) ≤ addressBits N) :
    (order (addressBits N) ((box N).length/4)).length*tick N ≤ permProfileClock tick arena N :=
  (Nat.mul_le_mul_right _ (order_count (BoxFin.blockCount_le valid) room)).trans (Nat.le_add_left ..)

theorem permProfile_arena (tick arena : ℕ → ℕ) (N : ℕ) : arena N ≤ permProfileClock tick arena N :=
  Nat.le_add_right ..

private theorem count_bound (N : ℕ) :
    (permPassCount N : ℝ) ≤ (32*140^2*16)*(1+Real.log (2+(addressBits N:ℝ)))^2 := by
  let k := addressBits N
  let L := 1+Real.log (2+(k:ℝ))
  have h := PhysicalWalshNode.FrontClock.clog_le k
  have nonneg := Real.log_nonneg (show (1:ℝ) ≤ 2+k by linarith [Nat.cast_nonneg (α := ℝ) k])
  have upper : 1+(Nat.clog 2 (k+1):ℝ) ≤ 4*L := by dsimp only [L] <;> linarith
  have sq := pow_le_pow_left₀ (by positivity) upper 2
  change ((32*140^2*(1+Nat.clog 2 (k+1))^2 : ℕ):ℝ) ≤ (32*140^2*16)*L^2
  push_cast
  linarith only [sq]

/-- On sufficiently large good inputs the logarithmic number of passes is
absorbed by the logarithmic factor of the row clock, with the same exponent. -/
theorem permProfile_rowClock {η : ℝ} {tick arena : ℕ → ℕ} (hη : 0 ≤ η)
    (good : ∀ᶠ N in atTop, tick N = nativeTick η N ∧ arena N = N) :
    RowClock η (permProfileClock tick arena) := by
  have passes := (nativeTick_rowClock hη).mulCount (count := permPassCount) (D := 32*140^2*16)
    (by norm_num) 2 (Eventually.of_forall count_bound)
  obtain ⟨C,pos,l,est⟩ := (RowClock.linear hη).add passes
  refine ⟨C,pos,l,?_⟩
  filter_upwards [est,good] with N bound eq
  simpa only [permProfileClock,eq.1,eq.2,id_eq] using bound

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerPermutationRunProfile
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The effective Fourier permutation row on all parameter guesses -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedLayer
open Filter IntegerMultiplication Code FixedCandidate DigitPacking SynchronizedPermutationBudget

variable {P : Type} [Primcodable P] {I : P → Type}
  (n : (p : P) → I p → ℕ) (h : ∀ p i, Directory (n p i)) (dir : (p : P) → I p → Bool)
  (D : P → ℕ) (eff : Computable D)
  (hd : ∀ p i, 4 ≤ (box (n p i)).length) (hn : ∀ p i, 2 ≤ n p i)
  (big : ∀ p i, BoxPasses (addressBits (n p i)) (D p) 2)

include eff hn big

/-- Every candidate executes the generated permutation. An eventually accurate
candidate attains its own native exponent at the row level, with time for every
switch batch and the surrounding tape scans. -/
theorem effectivePermutationMeasuredProfile (η : P → ℝ) (good : P → ℕ → Prop)
    (t s : (p : P) → NativePass (D p) → ℕ) (native : NativeMeasured D t s)
    (T S : P → ℕ)
    (ht : ∀ p (z : BatchState n h dir p), good p (n p z.1.val.instanceIndex) →
      let u := BatchState.sample n h dir D hd big z
      t p u ≤ T p*(nativeWork (η p) u.val.1+1))
    (hs : ∀ p (z : BatchState n h dir p), good p (n p z.1.val.instanceIndex) →
      let u := BatchState.sample n h dir D hd big z
      s p u ≤ S p*(u.val.1.volumeB+1)) :
    ∃ arena clock : P → ℕ → ℕ, EffectiveImplementsAt n h dir hd arena clock .permutation ∧
      (∀ p N, N ≤ arena p N ∧ arena p N ≤ clock p N) ∧
      ∀ p, (∀ᶠ N in atTop, good p N) → 0 ≤ η p →
        (∀ᶠ N in atTop, arena p N = N) ∧ RowClock (η p) (clock p) := by
  obtain ⟨tick,arena,nativeRows,space,profiles⟩ :=
    placedBatchProfiles n h dir D hd hn big η good t s native T S ht hs
  let clock p := permProfileClock (tick p) (arena p)
  have includes p N : arena p N ≤ clock p N := permProfile_arena _ _ _
  refine ⟨arena,clock,?_,fun p N => ⟨space p N,includes p N⟩,?_⟩
  · apply effectivePermutationFromPlacedBatchesAt_q684 n h dir D eff hd hn (fun p i => (big p i).fits)
      arena clock tick (fun p i => space p (n p i))
      (fun p i => (space p (n p i)).trans (includes p (n p i))) (fun _ => 1) _ nativeRows
    intro p i
    simpa only [Nat.one_mul] using
      (permProfile_rate (tick p) (arena p) (h p i) (big p i).fits).trans (Nat.le_succ _)
  · intro p selected positive
    have holds := selected.mono (fun N proof => profiles p N proof)
    exact ⟨holds.mono (fun _ z => z.2),permProfile_rowClock positive holds⟩

/-- Width-independent native measurements may be released only above a cutoff
depending on the guessed parameters. All smaller and inaccurate instances still
execute the same emitted file. -/
theorem effectivePermutationNativeProfile (η : P → ℝ) (good : P → Prop)
    (positive : ∀ p, good p → 0 ≤ η p)
    (t s : (p : P) → NativePass (D p) → ℕ) (native : NativeMeasured D t s)
    (release : ∀ p, good p → ∃ T S K : ℕ, ∀ u : NativePass (D p), K ≤ u.val.1.k →
      t p u ≤ T*(nativeWork (η p) u.val.1+1) ∧ s p u ≤ S*(u.val.1.volumeB+1)) :
    ∃ arena clock : P → ℕ → ℕ, EffectiveImplementsAt n h dir hd arena clock .permutation ∧
      (∀ p N, N ≤ arena p N ∧ arena p N ≤ clock p N) ∧
      ∀ p, good p → (∀ᶠ N in atTop, arena p N = N) ∧ RowClock (η p) (clock p) := by
  classical
  have pick p : ∃ T S K : ℕ, good p → ∀ u : NativePass (D p), K ≤ u.val.1.k →
      t p u ≤ T*(nativeWork (η p) u.val.1+1) ∧ s p u ≤ S*(u.val.1.volumeB+1) := by
    by_cases ok : good p
    · obtain ⟨T,S,K,bounds⟩ := release p ok
      exact ⟨T,S,K,fun _ => bounds⟩
    · exact ⟨0,0,0,fun hp => (ok hp).elim⟩
  choose T S K price using pick
  let eligible p N := good p ∧ K p ≤ addressBits N
  obtain ⟨arena,clock,machine,space,fast⟩ := effectivePermutationMeasuredProfile n h dir D eff hd hn big
    η eligible t s native T S (fun p z q => (price p q.1 (BatchState.sample n h dir D hd big z) q.2).1)
    (fun p z q => (price p q.1 (BatchState.sample n h dir D hd big z) q.2).2)
  refine ⟨arena,clock,machine,space,fun p ok => fast p ?_ (positive p ok)⟩
  exact (addressBits_tendsto_atTop.eventually_ge_atTop (K p)).mono (fun _ bound => ⟨ok,bound⟩)

end FixedLayer

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SelectedKernelPermutation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The generated Fourier permutation procedure on the common arithmetic tuple -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedCandidate.CandidateParameters
open KernelPass.ComputableSyntax

open IntegerMultiplication Filter FixedLayer DigitPacking SynchronizedPermutationBudget

/-- For each direction the emitted Fourier permutation command runs on every accepted
tuple. Sufficient low, high and exterior reserves give linear space and the midpoint
row clock. The threshold and the choice of resource estimates are proof data only. -/
theorem permutationProcedure_q684_oai (files : NativeFiles) (degree : ℕ) (dir : Bool) :
    Nonempty (Procedure degree (.permutation dir)) := by
  obtain ⟨m⟩ := permutationMeasurements files
  let η p := Generator.midExponent (exponent p)
  let n := operandWidth degree
  have hn p (x : Input degree p) : 2 ≤ n p x := (inputCut_ge_two degree p).trans x.property
  have big p (x : Input degree p) : BoxPasses (addressBits (n p x)) (exterior p) 2 :=
    (accepted_width x.property).2.2
  have pos p (_ : m.good p) : 0 ≤ η p := by dsimp [η] <;> linarith [(midpoint_bounds (exponent p)).1]
  obtain ⟨arena,clock,run,_,efficient⟩ := effectivePermutationNativeProfile n (directory degree)
    (fun _ _ => dir) exterior exterior_pr.to_comp (axes degree) hn big η m.good
    pos m.time m.space m.run (fun p h => ⟨1,1,0,fun u _ => by
      obtain ⟨time,space⟩ := m.sharp p h u
      rw [time,space]
      simp only [Nat.one_mul]
      exact ⟨Nat.le_succ _,Nat.le_succ _⟩⟩)
  refine ⟨⟨arena,clock,run,fun j => ?_⟩⟩
  filter_upwards [m.frequent j] with a ha
  filter_upwards [ha] with b hb
  filter_upwards [hb] with D ready
  obtain ⟨area,rate⟩ := efficient (j,a,b,D) ready
  exact ⟨⟨1,area.mono (fun N eq => by rw [eq,Nat.one_mul]; omega)⟩,rate⟩

end FixedCandidate.CandidateParameters

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684_oai := @OAI.Computability.NearSquareRoot.FixedCandidate.CandidateParameters.permutationProcedure_q684_oai
