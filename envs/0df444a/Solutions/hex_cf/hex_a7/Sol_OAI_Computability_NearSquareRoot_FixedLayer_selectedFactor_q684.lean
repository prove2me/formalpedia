-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T04:35:50.753357+00:00
-- url     : https://prove2.me/submissions/6d054dde-d3ab-4db9-9f6b-099ab838eff0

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
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Computability.TuringMachine.Config
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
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
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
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
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Basis.Prod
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
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Encodable.Pi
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
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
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
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_75.hex_44.Def_OAIQ684N020
import Definitions.hex_a4.hex_c7.Def_OAIQ684N021

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveFactor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch.leaf_zeroOpcode
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable numerical error budget from the raw template

Each opcode receives an integer bound from its declared bank sizes and its
literal signed numerators. The product of these bounds controls the decoded
template, including malformed syntax and the parser's default zero bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass KernelPass.ComputableSyntax KernelComputableDyadic PhysicalWalsh PhysicalWalshGrid

private theorem mass_lookup (l : List Code) (j : ℕ) :
    (coefficient (l.getD j zero)).1.natAbs ≤ mass l := by
  induction l generalizing j with
  | nil => simp [List.getD, coefficient, mass, zero]
  | cons c s ih =>
    cases j with
    | zero =>
      change ((c.1.1 : ℤ) - c.1.2).natAbs ≤ c.1.1 + c.1.2 + mass s
      exact (Int.natAbs_sub_le _ _).trans (Nat.le_add_right _ _)
    | succ j =>
      change (coefficient (s.getD j zero)).1.natAbs ≤ c.1.1+c.1.2+mass s
      exact (ih j).trans (Nat.le_add_left _ _)

private theorem score_empty (a : ℕ) : score (Packed.empty (a+1)) = 5 := by
  simp [score,Packed.empty,templateFactor,numericalFactor,coefficientFactor,mixGain]

private theorem score_zero (a : ℕ) : score (Packed.zeroRow (a+1)) = 6 := by
  simp [score,Packed.zeroRow,templateFactor,numericalFactor,coefficientFactor,mixGain]

private theorem score_leaf (a : ℕ) (op : Op) : score (Packed.leaf (a+1) op) ≤ budget op := by
  have hM (j : ℕ) := mass_lookup op.2.2 j
  have limit (c : Fin (arg op 1) → Fin (arg op 0) → Coefficient)
      (hc : ∀ b i, (c b i).1.natAbs ≤ mass op.2.2) :
      mixGain c ≤ arg op 1 * arg op 0 * mass op.2.2 := by
    unfold mixGain
    calc
      _ ≤ ∑ _ : Fin (arg op 1), ∑ _ : Fin (arg op 0), mass op.2.2 :=
        Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun i _ => hc b i
      _ = _ := by simp [Nat.mul_assoc]
  have scale : KernelScaleNorm.gain (KernelComputableSelector.table (q := arg op 0) op.2.2) ≤ 1 + mass op.2.2 := by
    apply Nat.add_le_add_left
    exact Finset.sup_le fun s _ => hM _
  unfold Packed.leaf
  split
  · let c := fun (b : Fin (arg op 1)) (i : Fin (arg op 0)) => coefficient (op.2.2.getD (b.val*arg op 0+i.val) zero)
    have hc := limit c (fun b i => hM _)
    change arg op 0 + (mixGain c + 1) + 4 ≤ budget op
    unfold budget
    nlinarith
  · split
    · split
      · split
        · change 1 + (0+1) + 4 ≤ budget op
          unfold budget
          omega
        · rw [score_zero]; unfold budget; omega
      · rw [score_zero]; unfold budget; omega
    · split
      · change 1 + (KernelScaleNorm.gain (KernelComputableSelector.table (q := arg op 0) op.2.2) + 1) + 4 ≤ _
        have hmass : mass op.2.2 + 1 ≤ (arg op 1+1)*(arg op 0+1)*(mass op.2.2+1) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        unfold budget
        omega
      · split
        · split
          · change 1 + (0+1) + 4 ≤ budget op
            unfold budget
            omega
          · rw [score_zero]; unfold budget; omega
        · rw [score_empty]; unfold budget; omega

private theorem score_seq {a : ℕ} (p q : Packed (a+1)) : score (Packed.seq p q) ≤ score p * score q := by
  obtain ⟨i,o,p⟩ := p
  obtain ⟨j,k,q⟩ := q
  by_cases h : k = i
  · subst k
    simp only [Packed.seq]
    change j + (templateFactor p * (templateFactor q + 1)) + 4 ≤
      (i + templateFactor p + 4) * (j + templateFactor q + 4)
    nlinarith
  · rw [Packed.seq,dite_eq_right h,score_empty]
    unfold score
    nlinarith

private theorem score_parallel {a : ℕ} (p q : Packed (a+1)) :
    score (Packed.parallel p q) ≤ score p * score q := by
  change p.i+q.i+max (templateFactor p.plan) (templateFactor q.plan)+4 ≤
    (p.i + templateFactor p.plan + 4) * (q.i + templateFactor q.plan + 4)
  rw [Nat.max_def]
  split <;> nlinarith

private theorem step_le {a : ℕ} (op : Op) (s : List (Packed (a+1))) :
    stackWeight ((Packed.algebra (a+1)).step op s) ≤ budget op * stackWeight s := by
  have hb : 25 ≤ budget op := by unfold budget; omega
  have merge (f : Packed (a+1) → Packed (a+1) → Packed (a+1))
      (hf : ∀ p q, score (f p q) ≤ score p * score q) :
      stackWeight (f (s.getD 0 (Packed.empty _)) (s.getD 1 (Packed.empty _)) :: s.drop 2) ≤
        budget op * stackWeight s := by
    cases s with
    | nil =>
      simpa [stackWeight,score_empty] using
        (hf (Packed.empty _) (Packed.empty _)).trans (by simpa [score_empty] using hb : _ ≤ budget op)
    | cons p s =>
      cases s with
      | nil =>
        change score (f p (Packed.empty _)) * 1 ≤ budget op * (score p * 1)
        simp only [mul_one]
        calc
          _ ≤ score p * score (Packed.empty _) := hf p _
          _ = 5*score p := by rw [score_empty,mul_comm]
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      | cons q s =>
        change score (f p q) * stackWeight s ≤ budget op * (score p*(score q*stackWeight s))
        exact (Nat.mul_le_mul_right _ (hf _ _)).trans (by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega))
  unfold Algebra.step
  split
  · exact merge Packed.seq score_seq
  · split
    · exact merge Packed.parallel score_parallel
    · exact Nat.mul_le_mul_right _ (score_leaf a op)

private theorem parse_score (a : ℕ) (ops : List Op) :
    score (Packed.decode (a+1) ops) ≤ 5 * wordWeight ops := by
  have run : stackWeight (ops.foldr (Packed.algebra (a+1)).step []) ≤ wordWeight ops := by
    induction ops with
    | nil => exact le_rfl
    | cons op w ih => exact (step_le op _).trans (Nat.mul_le_mul_left _ ih)
  have pos (s : List (Packed (a+1))) : 0 < stackWeight s := by
    induction s with
    | nil => exact Nat.zero_lt_one
    | cons p s ih => exact Nat.mul_pos (by unfold score; omega) ih
  generalize ht : ops.foldr (Packed.algebra (a+1)).step [] = s at run
  change score ((ops.foldr (Packed.algebra (a+1)).step []).getD 0 (Packed.empty _)) ≤ _
  rw [ht]
  cases s with
  | nil =>
    rw [List.getD_nil,score_empty]
    change 1 ≤ wordWeight ops at run
    omega
  | cons p ps =>
    change score p ≤ _
    change score p * stackWeight ps ≤ wordWeight ops at run
    exact ((Nat.le_mul_of_pos_right _ (pos _)).trans run).trans (by omega)

/-- Every typed square plan decoded from the literal raw program has this
numerical amplification bound, including on recursively substituted children. -/
theorem recursionFactor_le_rawFactor {a W : ℕ} (ops : List Op) (p : Plan (a+1) W W)
    (h : Packed.decode (a+1) ops = ⟨W,W,p⟩) : recursionFactor p ≤ rawFactor (a+1,ops) := by
  have hle := parse_score a ops
  rw [h] at hle
  change W + templateFactor p + 4 ≤ _ at hle
  unfold recursionFactor rawFactor
  rw [pow_two]
  exact Nat.mul_le_mul (by dsimp; omega) (by dsimp; omega)

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshTemplateAt
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Resource profiles for one emitted selected-Walsh program

The source depends on the parsed dimensions and the two physical subprograms.
A proof of its resource bounds may use different estimates for different
controller parameters. The command, its actual schedule mask and its rounded
output are independent of those estimates.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

set_option maxHeartbeats 1800000
noncomputable section
namespace FixedLayer

open IntegerMultiplication Code Space FixedPoint FixedCandidate DigitPacking
open FixedLayerTickets ShortFourier.BatchWord
open PhysicalWalsh PhysicalWalsh.GatherProgram PhysicalWalshNode
open KernelPass KernelPass.ComputableSyntax PhysicalWalshCompile.Dispatch
open EffectiveBoundedTask CommonRegisters GeneratorSyntax

theorem selectedFactor_q684_oai {num den : ℕ} {r : Raw} (sel : Selected num den r) :
    recursionFactor sel.plan ≤ rawFactor r := by
  simpa only [rawFactor] using recursionFactor_le_rawFactor r.2 sel.plan sel.decode

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.selectedFactor_q684_oai
