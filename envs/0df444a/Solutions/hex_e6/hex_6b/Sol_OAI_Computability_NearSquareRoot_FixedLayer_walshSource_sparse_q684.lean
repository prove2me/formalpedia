-- Prove2me | solution 1 for OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T05:01:37.289479+00:00
-- url     : https://prove2.me/submissions/5f3dec96-0ba0-44ff-bf17-34fccc809800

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
import Definitions.hex_b1.hex_59.Def_OAIIntMulTapes
import Definitions.hex_63.hex_0a.Def_OAIQ684E000
import Definitions.hex_cb.hex_9c.Def_OAIQ684E001
import Definitions.hex_18.hex_58.Def_OAIQ684E002
import Definitions.hex_6b.hex_98.Def_OAIQ684E003
import Definitions.hex_b6.hex_78.Def_OAIQ684N028
import Theorems.hex_cf.hex_a7.Thm_OAI_Computability_NearSquareRoot_FixedLayer_selectedFactor_q684

section
-- module Solutions.OAIQ684N.NearSquareRoot_BoundedBranch
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.IntegerMultiplication.Interface.instFintypeLtr _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.Schoolbook.Dispatch.Programs.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact space certificates for root constructors and branches

The cap is measured on the encoded per-register stacks, including parked data.
Inspecting and popping a constructor preserves that cap. Only the pending
return from the single-instruction pop requires an additional return address.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Space

open IntegerMultiplication IntegerMultiplication.Code

namespace BoundedFits

theorem pass {env : Env} {r : Deck} {cap depth : ℕ} (hc : DeckCap cap r) :
    BoundedFits env .pass r r 1 cap depth := ⟨1, le_rfl, .pass hc⟩

end BoundedFits

end Space

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionDiagonal
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean error in a streamed phase diagonal

The input is the represented vector at the beginning of the layer. Coefficient
errors scale with its Euclidean norm, whereas scalar rounding errors accrue in
quadrature over the array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

variable {ι : Type*} [Fintype ι]

/-- Uniform per-record errors in a complex array accumulate in quadrature. -/
theorem euclidean_norm_le_of_coordinates (z : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u) :
    ‖z‖ ≤ Real.sqrt (Fintype.card ι) * u := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    ∑ i, ‖z i‖ ^ 2 ≤ ∑ _i : ι, u ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _
    _ = _ := by simp

/-- Coordinatewise relative errors carry no dimension-dependent factor in ℓ². -/
theorem euclidean_norm_le_mul_of_coordinates (z x : EuclideanSpace ℂ ι) {u : ℝ}
    (hu : 0 ≤ u) (h : ∀ i, ‖z i‖ ≤ u * ‖x i‖) :
    ‖z‖ ≤ u * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (h i) 2

/-- Apply a diagonal to represented inputs, including a uniform absolute error
in its streamed coefficients and a uniform rounding error on every output. -/
theorem phaseLayer_error_le (c c' : ι → ℂ) (x y : EuclideanSpace ℂ ι)
    {u M : ℝ} (hu : 0 ≤ u) (hx : ‖x‖ ≤ M)
    (hc : ∀ i, ‖c' i - c i‖ ≤ u) (hy : ∀ i, ‖y i - c' i * x i‖ ≤ u) :
    ‖y - WithLp.toLp 2 (fun i => c i * x i)‖ ≤
      u * (M + Real.sqrt (Fintype.card ι)) := by
  let ideal : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c i * x i)
  let approx : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => c' i * x i)
  have hround : ‖y - approx‖ ≤ Real.sqrt (Fintype.card ι) * u :=
    euclidean_norm_le_of_coordinates _ hu hy
  have hcoef : ‖approx - ideal‖ ≤ u * ‖x‖ := by
    apply euclidean_norm_le_mul_of_coordinates _ _ hu
    intro i
    change ‖c' i * x i - c i * x i‖ ≤ u * ‖x i‖
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)
  calc
    ‖y - ideal‖ ≤ ‖y - approx‖ + ‖approx - ideal‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Real.sqrt (Fintype.card ι) * u + u * M :=
      add_le_add hround (hcoef.trans (mul_le_mul_of_nonneg_left hx hu))
    _ = _ := by ring

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGridQuantization
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Quantizing rational complex coefficients for the signed P192 record format

The source of a table entry is a pair of rationals, so component quantization is
executable even for a table prepared by a sequence approximation to a root of unity.
The separate comparison with the target coefficient accounts for that approximation.
For the final convolution scale, an encoded integer square-root program constructs
the signed record directly and incurs polynomial setup cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

theorem meaning_encodeNumerator {w a : ℕ} (p : ℕ) (ha : a < 2 ^ w) :
    Grid.meaning p w (encodeNumerator w a) = (a : ℂ) / 2 ^ p := by
  have hf : Grid.focus w (⟨a, 0⟩ : Grid.Cell) := by
    constructor
    · change |(a : ℤ)| < (2 : ℤ) ^ w
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ha
    · change |(0 : ℤ)| < (2 : ℤ) ^ w
      rw [abs_zero]
      positivity
  rw [Grid.meaning, encodeNumerator, Grid.recovers _ hf]
  simp [Grid.toC]


open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionInvSqrtWord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Downward-rounded reciprocal square roots on the integer multiplier's grid

For a positive axis length `a`, divide the integer square-root numerator at
fractional precision `p` by `a`. Both divisions round down, so the result is
exactly the floor of the target scaled by `2^p`. The setup program uses the
same binary words as the P192 square-root and Euclidean-division routines.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Bits

/-- Absolute error below one unit in the last place on the reciprocal grid. -/
theorem invSqrtNumerator_error {a : ℕ} (ha : 0 < a) (p : ℕ) :
    |(invSqrtNumerator a p : ℝ) / (2 : ℝ)^p - (Real.sqrt a)⁻¹| < 1 / (2 : ℝ)^p := by
  have hp : 0 < (2 : ℝ)^p := by positivity
  obtain ⟨hl, hu⟩ := invSqrtNumerator_interval ha p
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hp).2 hl)), neg_sub, sub_lt_iff_lt_add,
    ← add_div, lt_div_iff₀ hp]
  linarith

theorem invSqrtRecord_error {a p w : ℕ} (ha : 0 < a) (hw : p + 1 ≤ w) :
    ‖Grid.meaning p w (invSqrtRecord p w a) - ((Real.sqrt a)⁻¹ : ℝ)‖ < 1 / (2 : ℝ)^p := by
  rw [invSqrtRecord, meaning_encodeNumerator p (invSqrtNumerator_fits a hw)]
  have hc : ((invSqrtNumerator a p : ℝ) / 2 ^ p : ℝ) =
      ((invSqrtNumerator a p : ℂ) / 2 ^ p : ℂ) := by push_cast; rfl
  rw [← hc, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact invSqrtNumerator_error ha p

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterfly
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-precision direct Walsh butterfly

The odd selected address bit is treated by addition and subtraction on paired
records, followed by multiplication by a dyadic approximation to `1 / √2`.
The guard on the input is the full allowance at an internal layer boundary.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

/-- Signed record addition agrees exactly with complex addition or subtraction
when the scaled exact answer lies strictly inside the signed representation. -/
theorem butterflySum_value {p w : ℕ} (negative : Bool) (x y : Dusk.Grain w)
    (h : ‖butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y)‖ *
      (2 : ℝ)^p < 2^w) :
    Grid.meaning p w (butterflySum negative x y) =
      butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y) := by
  let c := butterflySum negative (Grid.aspect x) (Grid.aspect y)
  have hval : Grid.toC c / (2 : ℂ)^p =
      butterflySum negative (Grid.meaning p w x) (Grid.meaning p w y) := by
    cases negative <;> simp [c, butterflySum, Grid.meaning, sub_div, add_div]
  have hrep : Grid.wrapMap w c = butterflySum negative x y := by
    cases negative <;> simp [c, butterflySum]
  rw [← hval, ← hrep, Grid.meaning, Grid.recovers c]
  apply Grid.short _ (Grid.into _)
  rw [← hval, norm_div, norm_pow, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num,
    div_mul_cancel₀ _ (by positivity)] at h
  exact h

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyLayer
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One normalized Walsh bit with a computed binary scaling constant -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

variable (ι : Type*) [Fintype ι]

theorem butterflyCoefficient_error (k : ℕ) :
    ‖value k (butterflyCoefficient k) - (SynchronizedPair.w : ℂ)‖ ≤ 1 / (2 : ℝ)^(70*k) := by
  have h := invSqrtRecord_error (p := fractionBits k) (w := componentBits k) (by decide : 0 < 2)
    (by unfold fractionBits componentBits; omega)
  apply h.le.trans
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by unfold fractionBits; omega)

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_WalshPadding
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Spectator rows for the selected-bit Walsh transform

Pad the spectator field once to a multiple of `W ^ J`. Every child then gets a whole
number of rows, while each original row still contains all `2 ^ s` selected addresses.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace WalshPadding

open Filter

theorem paddedRows_lt {q W J : ℕ} (hW : 0 < W) : paddedRows q W J < q + W ^ J := by
  have hp : 0 < W ^ J := Nat.pow_pos hW
  unfold paddedRows
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.mul_comm]
  exact (Nat.div_mul_le_self _ _).trans_lt (by omega)

theorem paddedRows_le_double {q W J : ℕ} (hW : 0 < W) (hq : W ^ J ≤ q) :
    paddedRows q W J ≤ 2 * q := by
  have := paddedRows_lt (q := q) (J := J) hW
  omega

theorem batchModulus_le_poly {A s : ℕ} (hA : 2 ≤ A) (hs : 2 ≤ s) (W : ℕ) :
    W ^ depth A s ≤ (s / 2) ^ W := by
  have hbase := W.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hA W)
  calc
    W ^ depth A s ≤ (A ^ W) ^ depth A s := Nat.pow_le_pow_left hbase _
    _ = (A ^ depth A s) ^ W := by rw [← pow_mul, mul_comm, pow_mul]
    _ ≤ (s / 2) ^ W := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

/-- The sparse selection condition eventually leaves at least half the address
bits available as spectators, uniformly over every allowed choice of `s`. -/
theorem eventually_twice_selected_le (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℕ,
      (s : ℝ) ≤ c * k / Real.log (2 + k) → 2 * s ≤ k := by
  have htop : Tendsto (fun k : ℕ => Real.log (2 + k)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  filter_upwards [htop.eventually_ge_atTop (2 * c)] with k hk
  intro s hs
  have hpos : 0 < Real.log (2 + k) := lt_of_lt_of_le (by positivity : 0 < 2 * c) hk
  have he := (le_div_iff₀ hpos).mp hs
  have hh : (s : ℝ) * (2 * c) ≤ c * k :=
    (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg s)).trans he
  have : (2 : ℝ) * s ≤ k := by
    apply le_of_mul_le_mul_right (a := c) _ hc
    linarith only [hh]
  exact_mod_cast this

/-- Padding all levels of a Walsh piece simultaneously adds at most one copy
of the original array, uniformly over the selected bits. -/
theorem eventually_paddedRows_bound {A W : ℕ} (hA : 2 ≤ A) (hW : 0 < W)
    (c : ℝ) (hc : 0 < c) :
    ∀ᶠ k : ℕ in atTop, ∀ s : ℕ, (s : ℝ) ≤ c * k / Real.log (2 + k) →
      let q := 2 ^ (k - s)
      let q' := paddedRows q W (depth A s)
      W ^ depth A s ≤ q ∧ q ≤ q' ∧ q' ≤ 2 * q ∧
        2 ^ k ≤ q' * 2 ^ s ∧ q' * 2 ^ s ≤ 2 * 2 ^ k := by
  filter_upwards [eventually_twice_selected_le c hc, eventually_pow_le_two_pow_half W]
    with k hhalf hpoly
  intro s hs
  have hsk := hhalf s hs
  have he : W ^ depth A s ≤ 2 ^ (k - s) := by
    by_cases h : 2 ≤ s
    · calc
        W ^ depth A s ≤ (s / 2) ^ W := batchModulus_le_poly hA h W
        _ ≤ k ^ W := Nat.pow_le_pow_left (by omega) _
        _ ≤ 2 ^ (k / 2) := hpoly
        _ ≤ 2 ^ (k - s) := Nat.pow_le_pow_right (by decide) (by omega)
    · simpa [depth, show s / 2 = 0 by omega] using (Nat.one_le_two_pow (n := k - s))
  have hraw : 2 ^ (k - s) * 2 ^ s = 2 ^ k :=
    (pow_add 2 (k - s) s).symm.trans (by rw [Nat.sub_add_cancel (by omega)])
  dsimp only
  refine ⟨he, rows_le_paddedRows hW, paddedRows_le_double hW he, ?_, ?_⟩
  · rw [← hraw]
    exact Nat.mul_le_mul_right _ (rows_le_paddedRows hW)
  · calc
      paddedRows (2 ^ (k - s)) W (depth A s) * 2 ^ s ≤
        (2 * 2 ^ (k - s)) * 2 ^ s := Nat.mul_le_mul_right _ (paddedRows_le_double hW he)
      _ = 2 * 2 ^ k := by rw [Nat.mul_assoc, hraw]

end WalshPadding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPadProjection
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates and Euclidean error for padded spectator rows

Padding appends entire zero rows to the original prefix. Truncation reads the
same low ordinals after the computation. Each spectator transform acts within
one row, so the original result survives projection even if rounded operations
introduced error on the extra rows.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication
open scoped BigOperators

variable {n m e R : ℕ}

theorem extend_append {α : Type*} [Zero α] (x : Fin n → α) (e : ℕ) :
    extend (n+e) x = Fin.append x (fun _ : Fin e => 0) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [extend, j.isLt]
  · rw [Fin.append_right]; simp [extend, Fin.natAdd]

/-- The order and serialization coincide exactly with the actual padded tape. -/
theorem padded_ofFn {w : ℕ} (e : ℕ) (x : Fin n → Dusk.Grain w) :
    padded e (List.ofFn x) = (List.ofFn (extend (n+e) x)).map Dusk.mark := by
  simp [padded, extend_append, List.ofFn_fin_append, List.ofFn_const]

/-- Recover the original ordinal from an arbitrary padded output (also when
the output has nonzero entries on the extra rows). -/
theorem take_ofFn {α : Type*} (h : n ≤ m) (y : Fin m → α) :
    (List.ofFn y).take n = List.ofFn (project h y) := by
  apply List.ext_getElem
  · simp [min_eq_left h]
  · intro i h₁ h₂
    simp [project]

theorem meaning_zero (p w : ℕ) : Grid.meaning p w (0 : Dusk.Grain w) = 0 := by
  have f : Grid.focus w (0 : Grid.Cell) := by
    simp [Grid.focus, Grid.tiny]
  have e : Grid.aspect (0 : Dusk.Grain w) = 0 := by simpa using Grid.recovers _ f
  simp [Grid.meaning, e]

theorem norm_extend (n e : ℕ) (x : EuclideanSpace ℂ (Fin n)) :
    ‖(WithLp.toLp 2 (extend (n+e) (fun i => x i)) : EuclideanSpace ℂ _)‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add]
  simp [extend_append]

/-- Arbitrary prefix lengths contract the Euclidean norm, including the
case in which the prefix is empty. -/
theorem norm_project (h : n ≤ m) (y : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (project h (fun i => y i)) : EuclideanSpace ℂ _)‖ ≤ ‖y‖ := by
  classical
  let inc : Fin n ↪ Fin m := ⟨Fin.castLE h, fun a b hab => Fin.ext (congrArg (fun z : Fin m => z.val) hab)⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  change (∑ i, ‖y (inc i)‖^2) ≤ ∑ i, ‖y i‖^2
  rw [← Finset.sum_map (Finset.univ : Finset (Fin n)) inc (fun j => ‖y j‖^2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)

theorem project_error (h : n ≤ m) (x y : EuclideanSpace ℂ (Fin m)) :
    ‖(WithLp.toLp 2 (project h (fun i => x i)) : EuclideanSpace ℂ _) -
      WithLp.toLp 2 (project h (fun i => y i))‖ ≤ ‖x-y‖ :=
  norm_project h (x-y)

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingSetup
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical padded spectator array from compact width parameters

The machine is given two short unary bit counts and the marked data records.
It computes its extra-record count and produces the entire padded array with
one saved tally for the final truncation.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Padding

open IntegerMultiplication Code Space
open PaddingHeader (extra)

/-- Every added cell belongs to a complete spectator row. -/
theorem total (A : ℕ) {W k s : ℕ} (hW : 0 < W) (hs : s ≤ k) :
    2^k + extra A W k s = WalshPadding.paddedRows (2^(k-s)) W (WalshPadding.depth A s)*2^s := by
  have original : 2^k = 2^(k-s)*2^s := by rw [← pow_add, Nat.sub_add_cancel hs]
  rw [extra, original, ← Nat.add_mul, Nat.add_sub_of_le (WalshPadding.rows_le_paddedRows hW)]

end PhysicalWalsh.Padding

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_WalshPieces
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Partition into recursive Walsh pieces

The digit at position `j` counts the pieces of length `2 * A ^ j`.
One trailing bit uses the direct butterfly when the number of selected bits is odd.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

open Finset

theorem walsh_piece_cost_bound {A : ℕ} (hA : 1 < A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℕ, (∑ j : Fin (walshPieceDigits A s).length,
      ((walshPieceDigits A s).get j : ℝ) * ((2 : ℝ) * (A : ℝ) ^ (j : ℕ)) ^ ρ)
      ≤ C * (s : ℝ) ^ ρ := by
  let r := (A : ℝ) ^ ρ
  have hr : 1 < r := Real.one_lt_rpow (by exact_mod_cast hA) hρ
  have hr' : 0 < r - 1 := sub_pos.mpr hr
  refine ⟨(A * (2 : ℝ) ^ ρ) * r / (r - 1), by positivity, fun s => ?_⟩
  let digits := walshPieceDigits A s
  change (∑ j : Fin digits.length, (digits.get j : ℝ) * ((2 : ℝ) * A ^ (j : ℕ)) ^ ρ) ≤ _
  by_cases hs : s / 2 = 0
  · have hd : digits.length = 0 := by simp [digits, walshPieceDigits, hs]
    have : IsEmpty (Fin digits.length) := hd ▸ Fin.isEmpty'
    rw [Finset.sum_of_isEmpty]
    positivity
  have hlen : (A : ℝ) ^ digits.length ≤ A * (s : ℝ) := by
    exact_mod_cast (Nat.base_pow_length_digits_le A (s / 2) hA hs).trans
      (Nat.mul_le_mul_left A (Nat.div_le_self ..))
  have hgeom : (∑ j : Fin digits.length, r ^ (j : ℕ)) ≤ r * (s : ℝ) ^ ρ / (r - 1) := by
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hr.ne']
    apply div_le_div_of_nonneg_right _ hr'.le
    have hpow := Real.rpow_le_rpow (by positivity) hlen hρ.le
    rw [← Real.rpow_pow_comm (Nat.cast_nonneg A), Real.mul_rpow (by positivity)
      (Nat.cast_nonneg s)] at hpow
    exact (sub_le_self _ zero_le_one).trans hpow
  calc
    _ ≤ ∑ j : Fin digits.length, (A * (2 : ℝ) ^ ρ) * r ^ (j : ℕ) := by
      apply sum_le_sum
      intro j _
      have hd : (digits.get j : ℝ) ≤ A := by
        exact_mod_cast (Nat.digits_lt_base hA (List.get_mem digits j)).le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_pow_comm (Nat.cast_nonneg A)]
      dsimp only [r]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hd (by positivity)
    _ = (A * (2 : ℝ) ^ ρ) * ∑ j : Fin digits.length, r ^ (j : ℕ) := (mul_sum ..).symm
    _ ≤ (A * (2 : ℝ) ^ ρ) * (r * (s : ℝ) ^ ρ / (r - 1)) :=
      mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

/-- A per-piece recursion tree with branching `σ` and depth `j` has at
most `(σ + 1) ^ j` nodes. Summing this bound over all pieces gives a
polynomial bound on the number of invocations requiring local setup. -/
theorem walsh_piece_setup_bound {A : ℕ} (hA : 1 < A) (σ s : ℕ) :
    (∑ j : Fin (walshPieceDigits A s).length,
      ((walshPieceDigits A s).get j : ℝ) * ((σ : ℝ) + 1) ^ (j : ℕ)) ≤ (s : ℝ) ^ (σ + 1) := by
  let digits := walshPieceDigits A s
  have hd : digits.sum ≤ s := calc
    _ ≤ Nat.ofDigits A digits := Nat.sum_le_ofDigits _ hA.le
    _ = s / 2 := Nat.ofDigits_digits ..
    _ ≤ s := Nat.div_le_self ..
  have hsum : (∑ j : Fin digits.length, digits.get j) ≤ s := by
    simpa only [← List.sum_ofFn, List.ofFn_get] using hd
  have hσ : σ + 1 ≤ A ^ σ :=
    σ.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hA σ)
  have hnum : (∑ j : Fin digits.length, digits.get j * (σ + 1) ^ (j : ℕ)) ≤ s ^ (σ+1) := calc
    _ ≤ ∑ j : Fin digits.length, digits.get j * s ^ σ := by
      apply sum_le_sum
      intro j _
      have hwidth : A ^ (j : ℕ) ≤ s / 2 :=
        (Nat.lt_digits_length_iff hA _).mp j.isLt
      apply Nat.mul_le_mul_left
      calc
        _ ≤ (A ^ σ) ^ (j : ℕ) := Nat.pow_le_pow_left hσ _
        _ = (A ^ (j : ℕ)) ^ σ := Nat.pow_right_comm ..
        _ ≤ s ^ σ := Nat.pow_le_pow_left (hwidth.trans (Nat.div_le_self ..)) _
    _ = (∑ j : Fin digits.length, digits.get j) * s ^ σ := (sum_mul ..).symm
    _ ≤ s * s ^ σ := Nat.mul_le_mul_right _ hsum
    _ = _ := by rw [pow_succ']
  exact_mod_cast hnum

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixError
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding a common-denominator complex accumulator

A fixed dyadic row can first be accumulated exactly on Gaussian integers. Dropping the
common denominator bits truncates each signed component toward zero, so only one rounding
error per output record occurs, independently of the number of summands.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication

/-- Decoding the rounded accumulator differs by at most two grid units. -/
theorem round_error (p d w : ℕ) (z : Grid.Cell)
    (h : ‖Grid.toC z / (2 : ℂ)^d‖ < (2 : ℝ)^w) :
    ‖Grid.meaning p w (Grid.wrapMap w (Grid.divA d z)) -
      Grid.toC z / (2 : ℂ)^d / (2 : ℂ)^p‖ ≤ (2 : ℝ) / 2^p := by
  rw [Grid.meaning, Grid.recovers _ (divA_fits d w z h), ← sub_div, norm_div, norm_pow,
    show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  exact div_le_div_of_nonneg_right (Grid.embedded d z) (by positivity)

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelPassMixValue
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Common-denominator evaluation of a dyadic mixing row

The row constants determine one binary denominator. Multiplication by their signed
integer numerators and exact addition precede a single fixed-point division.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelPassMix

open IntegerMultiplication KernelPass Matrix
open scoped BigOperators

variable {i o A h : ℕ}

theorem frac_le_denom (r : Fin i → Coefficient) (j : Fin i) : (r j).2 ≤ denom r :=
  Finset.le_sup (f := fun j => (r j).2) (Finset.mem_univ j)

theorem numerator_eq (D : ℕ) (a : Coefficient) (ha : a.2 ≤ D) :
    (numerator D a : ℚ) = value a * 2 ^ D := by
  unfold numerator value
  push_cast
  conv_rhs => rw [show D = a.2 + (D - a.2) by omega, pow_add]
  field_simp

/-- Both components of the one-shift evaluation agree with the ideal row sum. -/
theorem toC_accum_div (r : Fin i → Coefficient) (x : Fin i → Grid.Cell) :
    Grid.toC (accum r x) / (2 : ℂ) ^ denom r =
      ∑ j, ((value (r j) : ℚ) : ℂ) * Grid.toC (x j) := by
  have num (j : Fin i) : (numerator (denom r) (r j) : ℂ) =
      (value (r j) : ℂ) * (2 : ℂ)^denom r := by
    exact_mod_cast numerator_eq _ _ (frac_le_denom r j)
  simp only [accum, map_sum, zsmul_eq_mul, map_mul, map_intCast, num, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j hj
  field_simp

/-- Numerical meaning with input records already on the common fractional grid. -/
theorem accum_meaning (r : Fin i → Coefficient) (p k : ℕ) (x : Fin i → Dusk.Grain k) :
    Grid.toC (accum r (Grid.aspect ∘ x)) / (2:ℂ)^denom r / (2:ℂ)^p =
      ∑ j, (value (r j) : ℂ) * Grid.meaning p k (x j) := by
  rw [toC_accum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Grid.meaning, mul_div_assoc]

end KernelPassMix

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleRecord
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One selected dyadic multiplication on a marked complex record -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleRecord
open IntegerMultiplication Code KernelPass KernelPassMix

private theorem row_meaning {w : ℕ} (c : Coefficient) (x : Dusk.Grain w) :
    Grid.toC (accum (row c) (fun _ => Grid.aspect x)) / (2:ℂ) ^ denom (row c)
      = (value c : ℂ) * Grid.toC (Grid.aspect x) := by
  simpa [row] using toC_accum_div (row c) (fun _ => Grid.aspect x)

theorem fits_of_norm {w : ℕ} (c : Coefficient) (x : Dusk.Grain w)
    (h : ‖(value c : ℂ) * Grid.toC (Grid.aspect x)‖ < (2:ℝ)^w) : fits c x :=
  divA_fits _ _ _ (by rwa [row_meaning])

/-- A selected real dyadic acts on both signed complex coordinates, with the
roundoff of one truncation on each. -/
theorem error {w : ℕ} (p : ℕ) (c : Coefficient) (x : Dusk.Grain w)
    (h : ‖(value c : ℂ) * Grid.toC (Grid.aspect x)‖ < (2:ℝ)^w) :
    ‖Grid.meaning p w (rounded c x) - (value c : ℂ) * Grid.meaning p w x‖ ≤ 2/(2:ℝ)^p := by
  have g := round_error p (denom (row c)) w (accum (row c) (fun _ => Grid.aspect x))
    (by rwa [row_meaning])
  rwa [row_meaning, mul_div_assoc] at g

end KernelScaleRecord

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A direct two-bit normalized Walsh pass on consecutive records

Each four-record group is one two-bit fiber. The columns and rows are in
ascending binary order, with the low bit first. The four signed accumulators
are shifted once, and every output returns to its slot in the flat stream.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open IntegerMultiplication Code KernelPass KernelPassMix

/-- Each output is within two grid units of its exact normalized two-bit row. -/
theorem entry_error {w : ℕ} (p : ℕ) (x : Fin 4 → Dusk.Grain w) (h : FitsGroup x) (b : Fin 4) :
    ‖Grid.meaning p w (transform x b) - ∑ a, (pairEntry (bits b) (bits a) : ℂ) * Grid.meaning p w (x a)‖
      ≤ 2 / (2 : ℝ)^p := by
  simpa only [transform, rounded, accum_meaning, coefficient_value] using
    round_error p (denom (coeff b)) w (accum (coeff b) (Grid.aspect ∘ x)) (h b)

end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The rounded selected-piece transform on an ordered flat stream

A node has one contiguous active bit field, surrounded by arbitrary prefix
and suffix spectators. Only the quotient and remainder of the prefix by the
batch width are used when splitting and merging. Moving to a child merely
reclassifies the other slots as spectators of its active field.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

private theorem child_congr {a W i o : ℕ} (p : Plan (a+1) i o) (s : Shape)
    (b c : Fin (a+1) → (v : Shape) → Data v → Data v)
    (agree : ∀ axis x, b axis s x = c axis s x)
    (x : Rows (layout (coords a W) Shape.w) s i) :
    (ops (coords a W) Shape.w (xor a) b).applyPlan p s x =
      (ops (coords a W) Shape.w (xor a) c).applyPlan p s x := by
  induction p with
  | mix _ | xor _ | scale _ _ _ => rfl
  | child axis => exact funext fun _ => agree axis _
  | seq p q hp hq => simp only [Ops.applyPlan, hp, hq]
  | parallel p q hp hq => simp only [Ops.applyPlan, hp, hq]

theorem run_base {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (s : Shape) (h : s.level=0) :
    run hW p s = base s := by simp [run, h, runWith]

theorem run_step {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (s : Shape) (hl : 0 < s.level) (x : Data s) :
    run hW p s x = unlane (a+1) hW s ((nodeOps hW p).applyPlan p s (lane (a+1) W s x)) := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
  rw [run, hj, runWith]
  apply congrArg (unlane (a+1) hW s)
  apply child_congr
  intro axis y
  simp only [run, descend, hj, Nat.succ_sub_one]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeGuard
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Range guards at the actual recursive Walsh inputs

For a terminal piece, each quadruple in each pair of spectator positions has
to fit the four accumulators. At a recursive node the mix and scale guards
apply only at instructions actually reached by the template; the child guard
recurses on the particular lane resulting from all preceding instructions.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

variable {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W)

private theorem guard_congr {U H R : Type} {l : Layout U H R} {A i o : ℕ}
    (f : Ops A l) (G G' : Guards A l) (u : U)
    (agree : ∀ {i o} (p : Plan A i o) (x : Rows l u i), isLeaf p = true → (G p u x ↔ G' p u x))
    (q : Plan A i o) (x : Rows l u i) : Ready f G q u x ↔ Ready f G' q u x := by
  induction q with
  | mix c => exact agree (.mix c) x rfl
  | xor g => exact agree (.xor g) x rfl
  | scale n t c => exact agree (.scale n t c) x rfl
  | child axis => exact agree (.child axis) x rfl
  | seq p q hp hq => exact and_congr (hq _) (hp _)
  | parallel p q hp hq => exact and_congr (hp _) (hq _)

theorem good_of_step {s : Shape} {x : Data s} (hs : 0 < s.level)
    (ready : Ready (nodeOps hW p) (nodeGuards hW p) p s (lane (a+1) W s x)) : Good hW p s x := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Good, hj, goodWith]
  apply (guard_congr _ _ _ s _ p _).mp ready
  intro i o t y leaf
  cases t with
  | mix _ | xor _ | scale _ _ _ => rfl
  | child axis => simp only [nodeGuards, guards, Good, descend, hj, Nat.succ_sub_one]
  | seq _ _ | parallel _ _ => cases leaf

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceGeometry
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordered headers for the even Walsh pieces

At digit position `j`, the lower digits occupy twice the remainder modulo
`A^j` selected bits. Each of the next pieces consumes another `2*A^j` bits.
Both spectator counts in the resulting header refer to the same padded array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open PhysicalWalshNode

theorem digit_eq_get {A : ℕ} (hA : 1 < A) (s : ℕ) (j : Fin (walshPieceDigits A s).length) :
    digit A s j = (walshPieceDigits A s).get j := by
  rw [digit, ← Nat.getD_digits _ _ hA]
  change (walshPieceDigits A s).getD _ _ = _
  exact List.getD_eq_get _ _ j

theorem offset_succ (A s j t : ℕ) :
    offset A s j (t+1) = offset A s j t + grow A j := by
  unfold offset grow
  ring

theorem offset_next (A s j : ℕ) :
    offset A s j (digit A s j) = offset A s (j+1) 0 := by
  simp only [offset, digit, pow_succ, Nat.mod_mul, zero_mul, add_zero]
  ring

theorem offset_end {A : ℕ} (hA : 1 < A) (s : ℕ) :
    offset A s (walshPieceDigits A s).length 0 = 2*(s/2) := by
  have h : s/2 < A^(walshPieceDigits A s).length := Nat.lt_base_pow_length_digits hA
  simp [offset, Nat.mod_eq_of_lt h]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaOps
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Framing specified commands for a Walsh agenda -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.AgendaOps

open IntegerMultiplication Code Space EffectiveBoundedTask

variable {I : Type} {c d : Cmd} {t s t' s' : I → ℕ} {u v w : I → Tree}

theorem easy {X Y : Type} [Codec X] [Codec Y] {f : X→Y} (h : Easy f) (x : I → X) :
    EffectiveBoundedTask.Runs h.choose (fun i => size (x i)) (fun i => size (x i)+size (x i))
      (fun i => send (x i)) (fun i => send (f (x i))) := by
  apply EffectiveBoundedTask.Runs.of_time
  obtain ⟨C,hc⟩ := h.choose_spec
  exact ⟨C,fun i => hc (x i)⟩

end PhysicalWalsh.AgendaOps

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSequence
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Running consecutive variable-cost pieces on one ordered stream

The command tests the physical agenda for the empty-list constructor. At a
cons it calls the same header-driven piece program, retains the remaining
headers, and tail-calls its own dispatcher. The integral clock sums the
individual piece costs. One arena holds the stream and the outstanding agenda.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Sequence

open IntegerMultiplication Code Space

variable {I H D : Type} [Codec H] [Codec D]

theorem size_drop (l : List H) (j : ℕ) : size (l.drop j) ≤ size l := by
  have h := size_append_right (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  have hpos := size_pos (l.take j)
  omega

/-- Chronological transfer for a generated finite agenda. The entry state and
result at index `j` may satisfy arbitrary numeric guards at each actual call. -/
theorem walkWith {step : Cmd} (hs : I → List H) (v : I → ℕ → D) (cost : I → ℕ → ℕ) (arena : I → ℕ)
    (room : ∀ i j, j ≤ (hs i).length → size (v i j) ≤ arena i)
    (piece : EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (hs i).length => cost z.1 z.2)
      (fun z => arena z.1) (fun z => send ((hs z.1).get z.2,v z.1 z.2))
      (fun z => send ((hs z.1).get z.2,v z.1 (z.2.val+1)))) :
    let G i := size (hs i)+arena i
    EffectiveBoundedTask.Runs (walkCmd H D step) (fun i => (G i+1) + ∑ j ∈ Finset.range (hs i).length, (cost i j+G i+1)) G
      (fun i => send (hs i,v i 0)) (fun i => send (v i (hs i).length)) := by
  intro G
  let X := (i : I) × Fin (hs i).length
  let head (z : X) := (hs z.1).get z.2
  let tail (z : X) := (hs z.1).drop (z.2.val+1)
  let p (z : X) := ((head z,tail z),v z.1 z.2)
  let q (z : X) := ((head z,v z.1 (z.2.val+1)),tail z)
  have hop := AgendaOps.compose (AgendaOps.compose (AgendaOps.easy easy_prepare p)
    (AgendaOps.left piece (fun z => send (tail z)))) (AgendaOps.easy easy_finish q)
  have remainingSize (z : X) : size (head z)+size (tail z)+1 ≤ size (hs z.1) := by
    have h := size_drop (hs z.1) z.2
    rwa [List.drop_eq_getElem_cons z.2.isLt,size_cons] at h
  let c := frame H D step
  have core : EffectiveBoundedTask.Runs c (fun z : X => cost z.1 z.2+G z.1) (fun z => G z.1)
      (fun z => send (p z)) (fun z => send (tail z,v z.1 (z.2.val+1))) := by
    apply hop.bound 8 8 <;> intro z
    all_goals
      have pairSize := remainingSize z
      have v0 := room z.1 z.2 z.2.isLt.le
      have v1 := room z.1 (z.2.val+1) z.2.isLt
      have h0 : size (p z) ≤ G z.1 + 2 := by
        simp only [p,size_prod,G]; omega
      have h1 : size (q z) ≤ G z.1 + 2 := by
        simp only [q,size_prod,G]; omega
    · change size (p z)+cost z.1 z.2+size (q z)+1 ≤ _
      omega
    · change max (max (size (p z)+size (p z)) (arena z.1+size (tail z)))
          (size (q z)+size (q z))+1 ≤ _
      dsimp only [G] at h0 h1 ⊢
      omega
  obtain ⟨C,hc⟩ := core
  let B := C+32
  let dep i := B*(G i+1)
  let weight i j := cost i j+G i+1
  let clock i j := G i+1+∑ n ∈ Finset.Ico j (hs i).length, weight i n
  have aux (i : I) (env : Env) (r : Deck) (base : ℕ) (hr : DeckCap base r) :
      ∀ j, j ≤ (hs i).length → BoundedFits (body c :: env) (body c)
        (pile 0 (send ((hs i).drop j,v i j)) r) (pile 0 (send (v i (hs i).length)) r)
        (B*clock i j) (base+dep i) (dep i) := by
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      let n := (hs i).length
      have hG : size (v i n) ≤ G i := (room i n le_rfl).trans (Nat.le_add_left ..)
      have spare : G i+3 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hc0 : DeckCap (base+dep i) (pile 0 (send (([] : List H),v i n)) r) :=
        (hr.pile 0 _).mono (by change base+size (([] : List H), v i n) ≤ _; simp only [size_prod,size_nil]; omega)
      have hbit := BoundedFits.bit (env:=body c :: env) (c:=fun _ => .pass) (d:=(pack 0).join ((pack 0).join (c.join (.again 0))))
          (b:=false) (BoundedFits.pass (hr.pile 0 _ |>.mono (show base+size (v i n) ≤ base+dep i by omega)))
          hc0.exposeFork (by omega : 1 ≤ dep i)
      have hbase := BoundedFits.pair (c:=fun _ => .pass) hbit hc0 (by omega)
      simp only [List.drop_length,clock,Finset.Ico_self,Finset.sum_empty,Nat.add_zero]
      exact hbase.mono (by dsimp only [B]; rw [Nat.add_mul]; omega) le_rfl le_rfl
    | of_succ j hj ih =>
      let z : X := ⟨i,⟨j,hj⟩⟩
      have hcore := hc z (body c :: env) r base hr
      have reserve : C*(G i+1)+1 ≤ dep i := by dsimp only [dep,B]; rw [Nat.add_mul]; omega
      have hcore' := hcore.mono le_rfl (Nat.add_le_add_left (Nat.le_of_lt reserve) base) le_rfl
      have hjoin := hcore'.join ih.again0 reserve
      obtain ⟨_,_,run⟩ := hcore
      have H : DeckCap (base+dep i) (pile 0 (send (p z)) r) :=
        (show DeckCap _ _ from run.start).mono (Nat.add_le_add_left (Nat.le_of_lt reserve) base)
      have ret₁ := (BoundedFits.pack _ _ r 0 _ (depth:=0) H).join hjoin (by omega)
      have ret₂ := (BoundedFits.pack _ _ _ 0 _ (depth:=0) H.exposeFork).join ret₁ (by omega)
      have nested := BoundedFits.pair (c:=fun _ => .pass) ret₂ H.exposeFork (by omega)
      have res := BoundedFits.pair (c:=fun _ => .pass) nested H (by omega)
      have clockStep : clock i j = clock i (j+1)+weight i j := by
        simp only [clock,Finset.sum_eq_sum_Ico_succ_bot hj (weight i)]; omega
      rw [List.drop_eq_getElem_cons hj]
      apply res.mono _ le_rfl le_rfl
      change 1+(1+(C*(cost i j+G i+1)+(B*clock i (j+1)+1)+2)+2)+2+4+4 ≤ _
      rw [clockStep]
      conv_rhs => rw [Nat.mul_add]
      dsimp only [weight,B]
      rw [Nat.add_mul C 32 (cost i j+G i+1)]
      omega
  refine ⟨B,fun i env r b hb => ?_⟩
  have run := (aux i env r b hb 0 (Nat.zero_le _)).tie
  simp only [List.drop_zero,clock,Nat.Ico_zero_eq_range] at run
  exact run.mono (by dsimp only [weight,B]; conv_rhs => rw [Nat.mul_add,Nat.mul_one]
                     omega) le_rfl le_rfl

open CommonRegisters GeneratorSyntax

end PhysicalWalsh.Sequence

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Executing the generated base-digit agenda

The complete list of recursive piece headers is constructed from the compact
width counters on tape. The integer clock counts the occurrences of every
recursion depth with exactly its base-`A` digit multiplicity.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode

theorem range_levels (l : List Shape) (f : ℕ → ℕ) :
    ∑ j ∈ Finset.range l.length, f (levelAt l j) = (l.map (fun u => f u.level)).sum := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  simp only [levelAt_fin]
  change (List.ofFn ((fun u : Shape => f u.level) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem schedule_sum_nat {A W : ℕ} (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (f : ℕ → ℕ) :
    ((schedule A W hW k s w).map (fun p => f p.level)).sum =
      ∑ j : Fin (walshPieceDigits A s).length, (walshPieceDigits A s).get j * f j := by
  simp only [schedule,List.map_flatten,List.sum_flatten,List.map_ofFn,Function.comp_def,List.sum_ofFn,
    shape, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,digit_eq_get hA,Nat.cast_id]

variable {I D : Type} [Codec D]

/-- The even-piece pass begins with only the three width counters and its
flat array. `piece` is one uniform command on the actual reached records. -/
theorem generatedSweepWith {A W : ℕ} {header step : Cmd} (d C : ℕ) (hA : 1 < A) (hW : 0 < W)
    (headerRun : EffectiveBoundedTask.Runs header
      (fun p : ℕ×ℕ×ℕ => C*(p.1+p.2.1+p.2.2+1)^d) (fun p => C*(p.1+p.2.1+p.2.2+1)^d)
      (fun p => send ((tally p.1,tally p.2.1),tally (p.2.2+1)))
      (fun p => send ((schedule A W hW p.1 p.2.1 p.2.2).map (Header.wire A))))
    (hs : ∀ p : ℕ×ℕ×ℕ, size ((schedule A W hW p.1 p.2.1 p.2.2).map (Header.wire A)) ≤
      C*(p.1+p.2.1+p.2.2+1)^d)
    (k s w : I → ℕ) (v : I → ℕ → D) (t : I → ℕ → ℕ) (space : I → ℕ) :
    let L i := schedule A W hW (k i) (s i) (w i)
    (∀ i j, j ≤ (L i).length → size (v i j) ≤ space i) →
    EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (L i).length => t z.1 ((L z.1).get z.2).level)
        (fun z => space z.1) (fun z => send (Header.wire A ((L z.1).get z.2),v z.1 z.2))
        (fun z => send (Header.wire A ((L z.1).get z.2),v z.1 (z.2.val+1))) →
    let G i := C*(k i+s i+w i+1)^d+space i
      let clock i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits A (s i)).length,
        (walshPieceDigits A (s i)).get j * (t i j+G i+1)
      EffectiveBoundedTask.Runs (agendaCmd D header step) clock G (fun i => send (((tally (k i),tally (s i)),tally (w i+1)),v i 0))
        (fun i => send (v i (L i).length)) := by
  intro L fit piece G clock
  let wires i := (L i).map (Header.wire A)
  let T i j := t i (levelAt (L i) j)
  have prep := AgendaOps.left (headerRun.on fun i => (k i,s i,w i)) (fun i => send (v i 0))
  have hp : EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (wires i).length => T z.1 z.2)
      (fun z => space z.1) (fun z => send ((wires z.1).get z.2,v z.1 z.2))
      (fun z => send ((wires z.1).get z.2,v z.1 (z.2.val+1))) := by
    let idx (z : (i : I) × Fin (wires i).length) : (i : I) × Fin (L i).length :=
      ⟨z.1,⟨z.2.val,by simpa only [wires,List.length_map] using z.2.isLt⟩⟩
    apply AgendaOps.conform (piece.on idx) _ (fun _ => rfl) _ _
    · intro z
      dsimp only [Function.comp_apply]
      rw [show T z.1 z.2 = t z.1 (levelAt (L z.1) (idx z).2) from rfl,levelAt_fin]
    all_goals intro z; simp only [Function.comp_apply,idx,wires,List.get_eq_getElem,List.getElem_map]
  have run := Sequence.walkWith wires v T space (by simpa only [wires,List.length_map] using fit) hp
  simp only [wires,List.length_map] at run
  have both := AgendaOps.compose prep run
  apply both.mono (fun i => ?_) (fun i => ?_)
  · let a := C*(k i+s i+w i+1)^d
    have sizeList : size (wires i) ≤ a := hs (k i,s i,w i)
    have g : size (wires i)+space i ≤ G i := Nat.add_le_add_right sizeList _
    change a+(size (wires i)+space i+1+∑ j ∈ Finset.range (L i).length, (T i j+(size (wires i)+space i)+1)) ≤ _
    have sumBound := Finset.sum_le_sum (s := Finset.range (L i).length) (fun j _ =>
      Nat.add_le_add_right (Nat.add_le_add_left g (T i j)) 1)
    have reduction := (range_levels (L i) (fun j => t i j+G i+1)).trans (schedule_sum_nat hA hW (k i) (s i) (w i) (fun j => t i j+G i+1))
    change (∑ j ∈ Finset.range (L i).length, (T i j+G i+1)) = _ at reduction
    rw [reduction] at sumBound
    have ha : a ≤ G i := Nat.le_add_right ..
    dsimp only [clock]
    omega
  · have hf := fit i 0 (Nat.zero_le _)
    exact max_le (Nat.add_le_add_left hf _) (Nat.add_le_add_right (hs (k i,s i,w i)) _)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceExecution
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounded even-piece execution on the padded record stream

The semantic trajectory calls the recursive rounded program at every active
piece of the generated schedule. A representation guard is required at these
actual calls. The geometry supplies every fanout divisibility witness and
keeps the padded record count fixed across the whole sequence.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

theorem trajectory_succ {w : ℕ} (l : List Shape) (j : Fin l.length) (h : (l.get j).w=w)
    (x : ℕ → Dusk.Grain w) :
    trajectory hw p l x (j.val+1) = castRow h (run hw p (l.get j)
      (castRow h.symm (trajectory hw p l x j))) := by
  simp only [trajectory,j.isLt,↓reduceDIte,List.get_eq_getElem] at h ⊢
  simp only [h,↓reduceDIte]

private theorem words_cast {u w : ℕ} (e : u=w) (N : ℕ) (x : ℕ → Dusk.Grain u) :
    words N (castRow e x) = words N x := by cases e; rfl

namespace Root

theorem stream_size (b : Root) (j : ℕ) :
    Code.size (b.stream hw p j) = (b.size (a:=a) (W:=W))*(4*(b.w+1)+4)+1 := by
  change Code.size ((List.range _).map (Dusk.mark ∘ b.stage hw p j)) = _
  rw [←List.map_map, Padding.marks_size,List.length_map,List.length_range]

end Root

/-- Input and output packets at each position of the actual finite agenda.
Their shape and charged ordinal array agree with the admitted node interface. -/
theorem reachedPackets (ha : 1<a+1) (b : Root) (cap : b.size (a:=a) (W:=W) ≤ 2^(b.w+1))
    (fits : b.Feasible hw p ha) (j : Fin (b.pieces (a:=a) hw).length) :
    let u := (b.pieces (a:=a) hw).get j
    ∃ v : Admissible hw p, v.val.shape = u ∧
      buffer (a+1) v.val.shape v.val.row = send (Header.wire (a+1) u,b.stream hw p j) ∧
      buffer (a+1) v.val.shape (run hw p v.val.shape v.val.row) =
        send (Header.wire (a+1) u,b.stream hw p (j.val+1)) := by
  intro u
  have geom := get_geometry hw ha b.k b.s b.w j
  let v : Admissible hw p := ⟨⟨u,b.reached hw p ha j,geom.2.2,fits j⟩,by
    change count (a+1) u ≤ 2^(u.w+1)
    exact geom.2.1.trans_le (cap.trans_eq (congrArg (fun n => 2^(n+1)) geom.1.symm))⟩
  refine ⟨v,rfl,?_,?_⟩
  · change send (Header.wire (a+1) u,words (count (a+1) u) (castRow _ _)) = _
    rw [geom.2.1,words_cast]
  · change send (Header.wire (a+1) u, words (count (a+1) u) _) =
      send (Header.wire (a+1) u,words _ (trajectory hw p (b.pieces hw) b.row (j.val+1)))
    rw [trajectory_succ hw p (b.pieces hw) j geom.1,words_cast]
    exact congrArg (fun n => send (Header.wire (a+1) u,words n
      (run hw p u (b.reached hw p ha j)))) geom.2.1

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBoundary
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One physical selected-Walsh pass through both padding boundaries

The original descriptor is retained during zero extension. The saved length
survives the variable-time recursive sweep, and the final prefix extraction
restores the compact two-counter header used by the terminal parity branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space

variable {I : Type}

theorem padded_words {w : ℕ} (n e : ℕ) (x : ℕ → Dusk.Grain w) :
    Padding.padded e ((List.range n).map x) = words (n+e) (zeroAfter n x) := by
  rw [map_range,Padding.padded_ofFn,words_ofFn]
  rfl

theorem take_words {w n m : ℕ} (hm : n ≤ m) (x : ℕ → Dusk.Grain w) :
    (((List.range m).map x).take n).map Dusk.mark = words n x := by
  rw [map_range,Padding.take_ofFn hm,words_ofFn]
  rfl

/-- The two saved counters and all six tape scans fit in one boundary budget. -/
theorem boundaryBudget (A W : ℕ) (hw : 0<W) (k s w : I → ℕ) (x y : (i : I) → ℕ → Dusk.Grain (w i))
    (sel : ∀ i,s i≤k i) (occ : ∀ i,PaddingHeader.extra A W (k i) (s i) ≤ 2^k i)
    (t r : I → ℕ) :
    let h i := ((tally (k i),tally (s i)),tally (w i+1))
    let n i := 2^k i
    let m i := extent A W (k i) (s i)
    let V i := n i*(w i+1)
    let init i := (h i,words (n i) (x i))
    let full i := (h i,(tally (n i),words (m i) (zeroAfter (n i) (x i))))
    let tail i := (((h i).1,tally (n i)),words (m i) (y i))
    ∀ i,
      size (init i)+(size (h i)+V i)+size (full i)+(size ((h i).1,tally (n i))+t i)+
      size (tail i)+(size (h i).1+(m i+1)*(w i+1))+1 ≤ 200*(V i+t i+1) ∧
      max (max (max (max (max (size (init i)+size (init i)) (V i+size (h i)))
      (size (full i)+size (full i))) (r i+size ((h i).1,tally (n i)))) (size (tail i)+size (tail i)))
        ((m i+1)*(w i+1)+size (h i).1)+1 ≤ 200*(V i+r i+1) := by
  intro h n m V init full tail i
  let e i := PaddingHeader.extra A W (k i) (s i)
  have mEq (i : I) : n i + e i = m i := Padding.total A hw (sel i)
  have kn : k i < n i := Nat.lt_two_pow_self
  have nn : 0 < n i := Nat.two_pow_pos _
  have nv : n i ≤ V i := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have wv : w i+1 ≤ V i := Nat.le_mul_of_pos_left _ nn
  have mn : m i ≤ 2*(n i) := by have he := occ i; change e i ≤ n i at he; have := mEq i; omega
  have headerSize : size (h i) ≤ 10*V i+8 := by
    have := sel i; simp only [h,size_prod,size_tally,tally_length]; omega
  have keySize : size (h i).1 ≤ 5*V i+3 := by
    have := sel i; simp only [h,size_prod,size_tally,tally_length]; omega
  have ruler : size (tally (n i)) ≤ 2*V i+1 := by rw [size_tally,tally_length]; omega
  have wordsSize (q : ℕ) (hq : q ≤ 2*(n i)) (z : ℕ → Dusk.Grain (w i)) : size (words q z) ≤ 16*V i+1 := by
    rw [words_size]
    have he := Nat.mul_le_mul_right (4*(w i+1)+4) hq
    calc
      _ ≤ 2*(n i)*(4*(w i+1)+4)+1 := Nat.add_le_add_right he _
      _ ≤ _ := by dsimp only [V]; ring_nf; omega
  have start := wordsSize _ (show n i ≤ 2*n i by omega) (x i)
  have padded := wordsSize _ mn (zeroAfter (n i) (x i))
  have stop := wordsSize _ mn (y i)
  have cut : (m i+1)*(w i+1) ≤ 3*V i := by
    exact (Nat.mul_le_mul_right (w i+1) (show m i+1 ≤ 3*n i by omega)).trans_eq (Nat.mul_assoc ..)
  have parked : size ((h i).1,tally (n i)) ≤ 7*V i+5 := by change size (h i).1+size (tally (n i))+1 ≤ _; omega
  have A' : size (init i) ≤ 26*V i+10 := by change size (h i)+size (words (n i) (x i))+1 ≤ _; omega
  have C' : size (full i) ≤ 28*V i+12 := by change size (h i)+(size (tally (n i))+size (words (m i) (zeroAfter (n i) (x i)))+1)+1 ≤ _; omega
  have E' : size (tail i) ≤ 23*V i+8 := by change size ((h i).1,tally (n i))+size (words (m i) (y i))+1 ≤ _; omega
  constructor <;> omega

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ideal action and Euclidean gain of a complete physical Walsh node

A node preserves both spectator fields. Its active field has even bit width
at every recursion level, including level zero. In packed physical order
the normalized matrix on that field is the rational paired-column kernel.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Kronecker PhysicalWalshNode KernelPass SynchronizedPadding

noncomputable section

theorem activeRow_at (k suffix : ℕ) (hs : 0 < suffix) (x : ℕ → ℂ) (g : ℕ) (b : Fin suffix)
    (j : Fin (2^k)) :
    activeRow k suffix x ((g*2^k+j.val)*suffix+b.val) =
      ∑ i : Fin (2^k), BoxFin.flatWalsh Finset.univ j i * x ((g*2^k+i.val)*suffix+b.val) := by
  let m := 2^k
  have hpos : 0 < m := by unfold m; positivity
  let n := (g*m+j.val)*suffix+b.val
  have nd : n / suffix = g*m+j.val := by
    unfold n
    rw [Nat.mul_comm _ suffix,Nat.mul_add_div hs,Nat.div_eq_of_lt b.isLt,Nat.add_zero]
  have nr : n % suffix = b.val := by
    unfold n
    rw [Nat.mul_comm _ suffix,Nat.mul_add_mod,Nat.mod_eq_of_lt b.isLt]
  have major : n/suffix/m = g := by
    rw [nd,Nat.mul_comm _ m,Nat.mul_add_div hpos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have minor : (⟨(n/suffix)%m,Nat.mod_lt _ hpos⟩ : Fin m) = j := Fin.ext (by
    change (n/suffix)%m = j.val
    rw [nd,Nat.mul_comm _ m,Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt])
  change ∑ i : Fin (2^k), BoxFin.flatWalsh Finset.univ (⟨(n/suffix)%m,_⟩ : Fin m) i *
    x ((n/suffix/m*m+i.val)*suffix+n%suffix) = _
  rw [minor,major,nr]

theorem ordinalIdeal (A : ℕ) (s : Shape) (x : ℕ → ℂ) (g : Fin s.pref) (b : Fin s.suff)
    (j : Address A s) :
    idealRow A s x ((g.val*2^grow A s.level+j.val)*s.suff+b.val) =
      ∑ i : Address A s, BoxFin.flatWalsh Finset.univ j i *
        x ((g.val*2^grow A s.level+i.val)*s.suff+b.val) :=
  activeRow_at _ _ s.suff_pos x g.val b j

theorem idealRow_isometry (A : ℕ) (s : Shape) (x : ℕ → ℂ) :
    WithLp.toLp 2 (fun i : Fin (count A s) => idealRow A s x i.val) =
      nodeIsometry A s (WithLp.toLp 2 (fun i => x i.val)) := by
  ext i
  obtain ⟨⟨⟨g,b⟩,j⟩,rfl⟩ := (ordinal A s).surjective i
  have eval (j : Address A s) : ((ordinal A s) ((g,b),j)).val =
      (g.val*2^grow A s.level+j.val)*s.suff+b.val := by
    change (b.val + s.suff*j.val) + (2^grow A s.level*s.suff)*g.val = _
    ring
  change idealRow A s x _ = ((block A s).submatrix (ordinal A s).symm (ordinal A s).symm *ᵥ
    (fun i => x i.val)) _
  rw [eval, ordinalIdeal, submatrix_mulVec_equiv]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.symm_symm, block, mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp [kroneckerMap_apply, one_apply, ite_mul, eval]

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRowFusion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fusion of adjacent Walsh fields in packed order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open Matrix Finset FlatWalshKernel
noncomputable section

private theorem join_val {hi lo : ℕ} (i : Fin (2^hi)) (j : Fin (2^lo)) :
    (joinBits hi lo (i,j)).val = 2^lo*i.val+j.val := by
  change j.val+2^lo*i.val = _
  omega

private theorem splitKernel {hi lo : ℕ} (u i : Fin (2^hi)) (v j : Fin (2^lo)) :
    BoxFin.flatWalsh univ (joinBits hi lo (u,v)) (joinBits hi lo (i,j)) =
      BoxFin.flatWalsh univ v j * BoxFin.flatWalsh univ u i := by
  rw [fullFlat, fullFlat, fullFlat, Fin.prod_univ_add]
  simp only [join_val, Fin.val_castAdd, Fin.val_natAdd,
    Nat.testBit_two_pow_mul_add _ v.isLt, Nat.testBit_two_pow_mul_add _ j.isLt]
  congr 1
  · apply prod_congr rfl
    intro p _
    simp [p.isLt]
  · apply prod_congr rfl
    intro p _
    simp

/-- A high field followed by its adjacent low field is exactly the Walsh
transform on their concatenation, for every positive trailing stride. -/
theorem activeRow_fuse (hi lo suffix : ℕ) (hs : 0 < suffix) (x : ℕ → ℂ) :
    activeRow lo suffix (activeRow hi (2^lo*suffix) x) =
      activeRow (lo+hi) suffix x := by
  funext n
  let m := 2^(lo+hi)
  let b : Fin suffix := ⟨n%suffix, Nat.mod_lt _ hs⟩
  let r : Fin m := ⟨n/suffix%m, Nat.mod_lt _ (by dsimp [m] <;> positivity)⟩
  let g := n/suffix/m
  obtain ⟨⟨u,v⟩,hu⟩ := (joinBits hi lo).surjective r
  have hn : n = (g*2^(lo+hi)+(joinBits hi lo (u,v)).val)*suffix+b.val := by
    rw [hu]
    change n = (n/suffix/m*m + n/suffix%m)*suffix + n%suffix
    rw [Nat.div_add_mod' _ _, Nat.div_add_mod' _ _]
  have joinForm (i : Fin (2^hi)) (j : Fin (2^lo)) :
      (g*2^(lo+hi)+(joinBits hi lo (i,j)).val)*suffix+b.val =
        ((g*2^hi+i.val)*2^lo+j.val)*suffix+b.val := by rw [join_val,pow_add]; ring
  have regroup (i : Fin (2^hi)) (j : Fin (2^lo)) :
      ((g*2^hi+i.val)*2^lo+j.val)*suffix+b.val =
        (g*2^hi+i.val)*(2^lo*suffix)+(j.val*suffix+b.val) := by ring
  have tail (j : Fin (2^lo)) : j.val*suffix+b.val < 2^lo*suffix := by
    have h := Nat.mul_le_mul_right suffix j.isLt
    calc
      _ < j.val*suffix+suffix := Nat.add_lt_add_left b.isLt _
      _ = (j.val+1)*suffix := by rw [Nat.add_mul, one_mul]
      _ ≤ _ := h
  conv_lhs => arg 4; rw [hn, joinForm]
  conv_rhs => arg 4; rw [hn]
  rw [activeRow_at _ _ hs, activeRow_at _ _ hs]
  rw [← (joinBits hi lo).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [regroup]
  change _ * activeRow hi (2^lo*suffix) x
    ((g*2^hi+u.val)*(2^lo*suffix)+(⟨j.val*suffix+b.val,tail j⟩ : Fin (2^lo*suffix)).val) = _
  rw [activeRow_at _ _ (Nat.mul_pos (Nat.two_pow_pos _) hs), Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [splitKernel, joinForm,regroup,mul_assoc]

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceIdeal
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact action of the full Walsh piece schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open PhysicalWalshNode FlatWalshNode
noncomputable section

private theorem fold_chain {α β : Type*} (f : β → α → β) (y : ℕ → β) {m : ℕ}
    (xs : Fin m → α) (h : ∀ j : Fin m, f (y j) (xs j) = y (j.val+1)) :
    (List.ofFn xs).foldl f (y 0) = y m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [ih (fun i => xs i.castSucc) (fun i => h i.castSucc)]
    exact h (Fin.last m)

/-- Exact transform after all even pieces have acted, in their physical order.
The unresolved low bit, if present, is still a spectator. -/
theorem ideal_even (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (x : ℕ → ℂ) :
    (schedule A W hW k s w).foldl (fun y p => idealRow A p y) x =
      activeRow (2*(s/2)) (2^(s%2)) x := by
  let partialRow (n : ℕ) := activeRow n (2^(s-n)) x
  have hstep (j t : ℕ) (ht : t < digit A s j) :
      idealRow A (shape A W hW k s w j t) (partialRow (offset A s j t)) =
        partialRow (offset A s j (t+1)) := by
    have hb := offset_add_grow_le ht
    let o := offset A s j t
    let L := grow A j
    have hpow : 2^(s-o) = 2^L*2^(s-o-L) := by
      rw [← pow_add]
      congr 1
      change s-offset A s j t = grow A j + (s-offset A s j t-grow A j)
      omega
    rw [offset_succ]
    change activeRow L (2^(s-o-L)) (activeRow o (2^(s-o)) x) =
      activeRow (o+L) (2^(s-(o+L))) x
    rw [hpow, activeRow_fuse _ _ _ (by positivity), Nat.add_comm L o, Nat.sub_add_eq]
  have hpart (j : ℕ) :
      (List.ofFn (fun t : Fin (digit A s j) => shape A W hW k s w j t)).foldl
        (fun y p => idealRow A p y) (partialRow (offset A s j 0)) =
          partialRow (offset A s (j+1) 0) := by
    rw [← offset_next]
    exact fold_chain _ (fun t => partialRow (offset A s j t)) _ (fun t => hstep j t t.isLt)
  have hstart : partialRow (offset A s 0 0) = x := by simp [partialRow]
  rw [← hstart] at ⊢
  conv_rhs => rw [hstart]
  rw [schedule, List.foldl_flatten, fold_chain _ (fun j => partialRow (offset A s j 0)) _ (fun j => hpart j)]
  rw [offset_end hA, show s%2 = s-2*(s/2) by omega]

/-- The final zero- or one-bit transform closes the selected field. The
identity case and the direct normalized butterfly are both included. -/
theorem ideal_complete (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (x : ℕ → ℂ) :
    activeRow (s%2) 1 ((schedule A W hW k s w).foldl (fun y p => idealRow A p y) x) =
      activeRow s 1 x := by
  rw [ideal_even A W hA hW]
  simpa only [mul_one, show s%2 + 2*(s/2) = s by omega] using
    activeRow_fuse (2*(s/2)) (s%2) 1 Nat.one_pos x

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowMatrix
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh matrix on a contiguous address window

Selecting the bits from `d` through `d+L-1` leaves the high quotient and
the low remainder fixed. On each such fiber the matrix entry is the
ordinary Walsh entry on the intervening `L` bits.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Finset

theorem mem_bits {n L d : ℕ} (h : d + L ≤ n) (p : Fin n) :
    p ∈ bits n L d h ↔ d ≤ p.val ∧ p.val < d + L := by
  constructor
  · intro hp
    obtain ⟨q, _, rfl⟩ := mem_image.mp hp
    change d ≤ q.val + d ∧ q.val + d < d + L
    omega
  · rintro ⟨hlo, hhi⟩
    refine mem_image.mpr ⟨⟨p.val - d, by omega⟩, mem_univ _, Fin.ext ?_⟩
    exact Nat.sub_add_cancel hlo

theorem middle_testBit {n L d : ℕ} (h : d + L ≤ n) (x : Fin (2^n)) (q : Fin L) :
    (middle L d x).val.testBit q.val = x.val.testBit (embed n L d h q).val := by
  simp only [middle, Nat.testBit_mod_two_pow, decide_eq_true q.isLt, Bool.true_and,
    Nat.testBit_div_two_pow]
  rfl

theorem offBits_window {n L d : ℕ} (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.offBits (bits n L d h) x y ↔
      x.val / 2^(d+L) = y.val / 2^(d+L) ∧ x.val % 2^d = y.val % 2^d := by
  constructor
  · intro he
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : i + (d+L) < n
      · exact he ⟨_, hi⟩ (by rw [mem_bits]; change ¬ (d ≤ i+(d+L) ∧ i+(d+L) < d+L); omega)
      · have hp : 2^n ≤ 2^(i+(d+L)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [Nat.testBit_eq_false_of_lt (x.isLt.trans_le hp), Nat.testBit_eq_false_of_lt (y.isLt.trans_le hp)]
    · apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < d
      · simp only [Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
        exact he ⟨i, by omega⟩ (by rw [mem_bits]; change ¬ (d ≤ i ∧ i < d+L); omega)
      · simp [Nat.testBit_mod_two_pow, hi]
  · rintro ⟨hh, hl⟩ p hp
    rw [mem_bits] at hp
    by_cases hlo : p.val < d
    · simpa only [Nat.testBit_mod_two_pow, decide_eq_true hlo, Bool.true_and] using
        congrArg (fun t : ℕ => t.testBit p.val) hl
    · have hhi : d+L ≤ p.val := by omega
      simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel hhi] using
        congrArg (fun t : ℕ => t.testBit (p.val - (d+L))) hh

theorem overlap_window {n L d : ℕ} (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.physicalOverlap (bits n L d h) x y =
      BoxFin.physicalOverlap univ (middle L d x) (middle L d y) := by
  unfold BoxFin.physicalOverlap bits
  rw [filter_image, card_image_of_injective _ (embed n L d h).injective]
  congr 1
  apply filter_congr
  intro i _
  rw [middle_testBit h, middle_testBit h]

/-- Extracting the active field identifies every nonzero entry with its
full Walsh matrix entry. This also covers empty and full-width windows. -/
theorem flatWalsh_window (n L d : ℕ) (h : d + L ≤ n) (x y : Fin (2^n)) :
    BoxFin.flatWalsh (bits n L d h) x y =
      if x.val / 2^(d+L) = y.val / 2^(d+L) ∧ x.val % 2^d = y.val % 2^d then
        BoxFin.flatWalsh univ (middle L d x) (middle L d y) else 0 := by
  classical
  have hu : BoxFin.offBits univ (middle L d x) (middle L d y) := fun p hp => (hp (mem_univ p)).elim
  simp only [BoxFin.flatWalsh, Matrix.of_apply, offBits_window, overlap_window, hu, ite_true, if_true]
  rw [bits, card_image_of_injective _ (embed n L d h).injective]

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshWindowRows
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ordinal rows of an embedded binary Walsh window -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshWindow

open Matrix FlatWalshNode

theorem pack_val (P L d n : ℕ) (width : P+L+d=n) (p : Fin (2^P)) (b : Fin (2^d)) (y : Fin (2^L)) :
    (pack P L d n width ((p,b),y)).val = (p.val*2^L + y.val)*2^d+b.val := by
  change b.val + 2^d*y.val + (2^L*2^d)*p.val = _
  ring

theorem pack_split (P L d n : ℕ) (width : P+L+d=n) (p : Fin (2^P)) (b : Fin (2^d)) (y : Fin (2^L)) :
    (pack P L d n width ((p,b),y)).val%(2^d) = b.val ∧
      (pack P L d n width ((p,b),y)).val/(2^d)%(2^L) = y.val ∧
      (pack P L d n width ((p,b),y)).val/(2^(d+L)) = p.val := by
  rw [pack_val, pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_comm _ (2^d), Nat.mul_add_mod,
    Nat.mod_eq_of_lt b.isLt, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt b.isLt, Nat.add_zero,
    Nat.mul_comm p.val (2^L), Nat.mul_add_mod, Nat.mod_eq_of_lt y.isLt,
    Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt y.isLt, Nat.add_zero]
  exact ⟨rfl,rfl,rfl⟩

/-- Applying a selected-window matrix to an input with arbitrary external
spectator fields equals a contiguous physical child transform. -/
theorem activeRow_window (P L d n : ℕ) (width : P+L+d=n) (suffix : ℕ) (hs : 0 < suffix)
    (g : ℕ) (t : Fin suffix) (v : ℕ → ℂ) (z : Fin (2^n))
    (K : Matrix (Fin (2^n)) (Fin (2^n)) ℂ)
    (entry : ∀ p b y q c x, K (pack P L d n width ((p,b),y)) (pack P L d n width ((q,c),x)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y x else 0) :
    activeRow L (2^d*suffix) v ((g*2^n+z.val)*suffix+t.val) =
      ∑ u : Fin (2^n), K z u * v ((g*2^n+u.val)*suffix+t.val) := by
  classical
  obtain ⟨⟨⟨p,b⟩,y⟩,rfl⟩ := (pack P L d n width).surjective z
  let b' := finProdFinEquiv (b,t)
  have low : b'.val = b.val*suffix+t.val := by
    change t.val+suffix*b.val = _; ring
  have pos (q : Fin (2^L)) :
      (g*2^n + (pack P L d n width ((p,b),q)).val)*suffix+t.val =
        ((g*2^P+p.val)*2^L+q.val)*(2^d*suffix)+b'.val := by
    rw [pack_val, low, ← width, pow_add, pow_add]; ring
  rw [pos, activeRow_at L _ (Nat.mul_pos (Nat.two_pow_pos _) hs)]
  rw [← (pack P L d n width).sum_comp]
  simp only [Fintype.sum_prod_type, entry, ite_mul, zero_mul]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single b]
    · simp only [and_self, ite_true, if_true, pos]
    · intro b₁ _ h
      simp [Ne.symm h]
    · simp
  · intro p₁ _ h
    simp [Ne.symm h]
  · simp

end FlatWalshWindow

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedMeaning
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected Walsh matrix realized by the complete contiguous schedule -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Matrix FlatWalshNode FlatWalshWindow PhysicalWalshNode
noncomputable section

/-- The ideal terminal one-bit pass is the same normalized pair operation
used by the rounded physical butterfly. -/
theorem odd_butterfly (x : ℕ → ℂ) (g : ℕ) (b : Bool) :
    activeRow 1 1 x (2*g + (if b then 1 else 0)) =
      (SynchronizedPair.w : ℂ)*FixedPoint.butterflySum b (x (2*g)) (x (2*g+1)) := by
  let j : Fin (2^1) := if b then 1 else 0
  have eq := activeRow_at 1 1 Nat.one_pos x g (0 : Fin 1) j
  simp_rw [FlatWalshKernel.fullFlat, Fin.prod_univ_one] at eq
  simp only [pow_one] at eq
  cases b <;>
    simp [j, FlatWalshKernel.bitFactor, FixedPoint.butterflySum, Nat.mul_comm g] at eq ⊢ <;>
    rw [eq] <;> ring

/-- On original packed addresses the completed action is the normalized
selected-bit matrix for the low contiguous field, including empty fields. -/
theorem activeRow_low (k s : ℕ) (hs : s ≤ k) (x : ℕ → ℂ) :
    (fun i : Fin (2^k) => activeRow s 1 x i.val) =
      BoxFin.flatWalsh (bits k s 0 (by omega)) *ᵥ (fun i => x i.val) := by
  funext z
  let P := k-s
  have width : P+s+0=k := by dsimp [P]; omega
  let K := BoxFin.flatWalsh (bits k s 0 (by omega))
  have ent p b y q c u : K (pack P s 0 k width ((p,b),y)) (pack P s 0 k width ((q,c),u)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y u else 0 := by
    dsimp only [K]
    rw [flatWalsh_window]
    have hy := pack_split P s 0 k width p b y
    have hu := pack_split P s 0 k width q c u
    have ey : middle s 0 (pack P s 0 k width ((p,b),y)) = y := Fin.ext hy.2.1
    have eu : middle s 0 (pack P s 0 k width ((q,c),u)) = u := Fin.ext hu.2.1
    simp only [hy.2.2, hu.2.2, hy.1, hu.1, ey, eu, Fin.val_inj]
  have H := activeRow_window P s 0 k width 1 Nat.one_pos 0 0 x z K ent
  simpa only [pow_zero, one_mul, Fin.val_zero, zero_mul, zero_add, mul_one, add_zero,
    Matrix.mulVec, dotProduct] using H

/-- Matrix specification of the complete ordered traversal, on the
original array after discarding any extra spectator rows. -/
theorem ideal_selected (A W : ℕ) (hA : 1 < A) (hW : 0 < W) (k s w : ℕ) (hs : s ≤ k)
    (x : ℕ → ℂ) :
    (fun z : Fin (2^k) => activeRow (s%2) 1
      ((schedule A W hW k s w).foldl (fun y p => idealRow A p y) x) z.val) =
      BoxFin.flatWalsh (bits k s 0 (by omega)) *ᵥ (fun i => x i.val) := by
  rw [ideal_complete A W hA hW]
  exact activeRow_low k s hs x

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionButterflyStrong
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.coprime_eq _root_.OAI.Computability.NearSquareRoot.BoxCoprimeTest.gcd_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Error of the final odd butterfly on a perturbed even-layer output -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FixedPoint

open IntegerMultiplication

private theorem roundBranch14 {k : ℕ} (sign : Bool) (x y c : Record k)
    (hx : ‖value k x‖ ≤ (2:ℝ)^(14*k)) (hy : ‖value k y‖ ≤ (2:ℝ)^(14*k))
    (hc : ‖value k c‖ ≤ 2) :
    ‖value k (normalizedBranch k sign x y c) -
      value k c * butterflySum sign (value k x) (value k y)‖ ≤ 1/(2:ℝ)^(70*k) := by
  let b := butterflySum sign (value k x) (value k y)
  have hb : ‖b‖ ≤ 2*(2:ℝ)^(14*k) := by
    have hs : ‖b‖ ≤ ‖value k x‖+‖value k y‖ := by
      cases sign
      · exact norm_add_le ..
      · exact norm_sub_le ..
    linarith
  have room : 4*(2:ℝ)^(14*k)*2^fractionBits k+2 < 2^componentBits k := by
    rw [fractionBits,componentBits,pow_succ,pow_add (2:ℝ) (96*k) 4]
    have mul : (2:ℝ)^(14*k)*2^(70*k)=2^(84*k) := by rw [←pow_add]; congr 1; omega
    have range : (2:ℝ)^(84*k)≤2^(96*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [mul,range,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := 96*k)]
  have hv : value k (butterflySum sign x y) = b := by
    apply butterflySum_value
    have := mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 2^fractionBits k)
    nlinarith only [this,room,mul_nonneg (pow_nonneg (by norm_num : (0:ℝ)≤2) (14*k))
      (pow_nonneg (by norm_num : (0:ℝ)≤2) (fractionBits k))]
  have fit : ‖value k (butterflySum sign x y)*value k c‖ * (2:ℝ)^fractionBits k + 2 <
      2^componentBits k := by
    rw [norm_mul,hv]
    apply lt_of_le_of_lt _ room
    apply add_le_add _ le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [mul_right_comm _ _ (2:ℝ), show (2:ℝ)*2=4 by norm_num] using
      mul_le_mul hb hc (norm_nonneg _) (by positivity)
  have e := Grid.confident (fractionBits k) (butterflySum sign x y) c fit
  change ‖value k (normalizedBranch k sign x y c) - value k (butterflySum sign x y)*value k c‖ ≤ _ at e
  rw [hv, mul_comm b] at e
  apply e.trans_eq
  rw [fractionBits, pow_succ]
  field_simp

/-- The shared scalar error is relative to the total norm of the exact
sum/difference array. Only fixed-point multiplication errors accumulate with
the square root of the number of output records. -/
theorem directWalshLayer_error55 {ι : Type*} [Fintype ι] {k : ℕ} (hk : 1≤k)
    (hcard : Fintype.card (ι × Bool) ≤ 2^k) (x : ι × Bool → Record k) (c : Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k))
    (hc : ‖value k c - (SynchronizedPair.w:ℂ)‖ ≤ 1/(2:ℝ)^(70*k)) :
    ‖recordArray (fun j : ι × Bool => normalizedBranch k j.2 (x (j.1,false)) (x (j.1,true)) c) -
      (WithLp.toLp 2 (fun j : ι × Bool => (SynchronizedPair.w:ℂ) *
        butterflySum j.2 (value k (x (j.1,false))) (value k (x (j.1,true)))) :
          EuclideanSpace ℂ (ι × Bool))‖ ≤ 1/(2:ℝ)^(55*k) := by
  let b : EuclideanSpace ℂ (ι × Bool) := WithLp.toLp 2 (fun j =>
    butterflySum j.2 (value k (x (j.1,false))) (value k (x (j.1,true))))
  have root : 0 < Real.sqrt 2 := by positivity
  have inv : (Real.sqrt 2:ℂ)*(SynchronizedPair.w:ℂ)=1 := by
    unfold SynchronizedPair.w
    norm_cast
    exact mul_inv_cancel₀ root.ne'
  have eqb : b = (Real.sqrt 2:ℂ) • directWalsh ι (recordArray x) := by
    ext j
    change _ = (Real.sqrt 2:ℂ)*((SynchronizedPair.w:ℂ)*_)
    rw [← mul_assoc, inv, one_mul]
    rfl
  have bn : ‖b‖ ≤ (3/2)*(2:ℝ)^(14*k) := by
    rw [eqb, norm_smul, LinearIsometry.norm_map, Complex.norm_real, Real.norm_eq_abs, abs_of_pos root]
    apply mul_le_mul _ hx (norm_nonneg _) (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have cs : ‖value k c‖ ≤ 2 := by
    have h := norm_le_norm_sub_add (value k c) (SynchronizedPair.w:ℂ)
    have hs : SynchronizedPair.w ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by unfold SynchronizedPair.w; positivity)] at h
    linarith [(div_le_one (by positivity : (0:ℝ)<2^(70*k))).mpr (one_le_pow₀ (by norm_num))]
  have entry (j : ι × Bool) : ‖value k (x j)‖ ≤ (2:ℝ)^(14*k) :=
    (PiLp.norm_apply_le (recordArray x) j).trans hx
  apply (phaseLayer_error_le (fun _ : ι × Bool => (SynchronizedPair.w:ℂ)) (fun _ => value k c) b _
    (by positivity) bn (fun _ => hc) (fun j => roundBranch14 j.2 _ _ c (entry _) (entry _) cs)).trans
  have hd : Real.sqrt (Fintype.card (ι × Bool)) ≤ (2:ℝ)^k := by
    have hN : (Fintype.card (ι × Bool):ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hcard
    exact (Real.sqrt_le_sqrt hN).trans (Real.sqrt_le_self_iff.mpr (.inr (one_le_pow₀ (by norm_num))))
  have dim : (2:ℝ)^k*2 ≤ 2^(14*k) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have margin : (3/2)*(2:ℝ)^(14*k) + Real.sqrt (Fintype.card (ι × Bool)) ≤ 2^(15*k) := by
    apply le_trans _ (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 14*k+1≤15*k by omega))
    rw [pow_succ]
    linarith
  apply (mul_le_mul_of_nonneg_left margin (by positivity)).trans_eq
  rw [show 70*k = 55*k+15*k by omega, pow_add]
  field_simp

end FixedPoint

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOddCoordinates
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Ordinal coordinates of the physical odd Walsh pass -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication FixedPoint ButterflyTask FlatWalshNode
variable {k : ℕ}

noncomputable section


theorem ideal_at (hk : 1 ≤ k) (v : ℕ → ℂ) (j : Fin (2^k)) :
    ideal hk (WithLp.toLp 2 (fun i => v i.val)) j = activeRow 1 1 v j.val := by
  obtain ⟨⟨g,b⟩,rfl⟩ := (pack hk).surjective j
  change (SynchronizedPair.w : ℂ) * butterflySum ((pack hk).symm (pack hk (g,b))).2
    (v ((pack hk (((pack hk).symm (pack hk (g,b))).1,false))).val)
    (v ((pack hk (((pack hk).symm (pack hk (g,b))).1,true))).val) = _
  simp only [Equiv.symm_apply_apply, pack_val, Bool.false_eq_true, ite_false, if_false, add_zero, ite_true, if_true]
  exact (Pieces.odd_butterfly v g b).symm

theorem group_norm (hk : 1 ≤ k) (x : Fin (2^k) → Record k) :
    ‖recordArray (x ∘ pack hk)‖ = ‖recordArray x‖ := (ProductRecovery.pull (pack hk)).norm_map (recordArray x)

/-- A pair-coordinate error certificate with any threshold becomes an
identical error bound on increasing tape ordinals. -/
theorem output_error_of_direct (hk : 1 ≤ k) (x : Fin (2^k) → Record k) {ε : ℝ}
    (he : ‖recordArray (arrayOutput (x ∘ pack hk)) - directWalsh _
      (recordArray (x ∘ pack hk))‖ ≤ ε) :
    ‖recordArray (output hk x) - ideal hk (recordArray x)‖ ≤ ε := by
  rw [← (ProductRecovery.pull (pack hk).symm).norm_map] at he
  rwa [map_sub] at he

/-- Headroom for applying the terminal pair pass after an already-rounded
even traversal. -/
theorem output_error55 (hk : 1 ≤ k) (x : Fin (2^k) → Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)) :
    ‖recordArray (output hk x) - ideal hk (recordArray x)‖ ≤ 1/(2:ℝ)^(55*k) := by
  apply output_error_of_direct
  have card : Fintype.card (Fin (2^(k-1)) × Bool) ≤ 2^k := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] using (span hk).le
  exact directWalshLayer_error55 hk card (x ∘ pack hk) _ ((group_norm hk x).trans_le hx)
    (butterflyCoefficient_error k)

end
end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshOdd
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conditional normalized butterfly on the terminal selected bit

After truncating the padded spectator rows, the last selected bit is the
low bit of the ordered record stream. The controller reads the parity of
the selected width from its unary tally and forwards the precision ruler to
the normalized butterfly precisely on the odd branch.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Odd

open IntegerMultiplication Code Space FixedPoint Matrix

variable {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i)
  (x y : (i : I) → Fin (2^k i) → Record (k i))

noncomputable section

theorem finishIdeal_at {k s : ℕ} (hs : s ≤ k) (v : ℕ → ℂ) (j : Fin (2^k)) :
    finishIdeal k s (WithLp.toLp 2 (fun i => v i.val)) j =
      FlatWalshNode.activeRow (s%2) 1 v j.val := by
  by_cases h : s%2 = 1
  · have h1 : 1 ≤ k := by omega
    simpa [finishIdeal,h1,h] using ideal_at h1 v j
  · have h0 : s%2 = 0 := by omega
    simp [finishIdeal,h0]

/-- Arithmetic headroom and error for the terminal pass on an array that
already contains rounding error from the even sweep. -/
theorem finish_error55 {k : ℕ} (s : ℕ) (x : Fin (2^k) → Record k)
    (hx : ‖recordArray x‖ ≤ (2:ℝ)^(14*k)) :
    ‖recordArray (finish s x) - finishIdeal k s (recordArray x)‖ ≤ 1/(2:ℝ)^(55*k) := by
  by_cases h : 1 ≤ k ∧ s%2 = 1
  · simpa only [finish,finishIdeal,dite_eq_left h] using output_error55 h.1 x hx
  · simp [finish,finishIdeal,h]

/-- Carry the accumulated error from the even agenda through the final
isometry and identify the exact target as the selected Walsh matrix. -/
theorem complete_error (A W : ℕ) (hA : 1 < A) (hW : 0 < W) {k s : ℕ} (hs : s ≤ k)
    (w : ℕ) (u : ℕ → ℂ) (z : Fin (2^k) → Record k) (guard : ‖recordArray z‖ ≤ (2:ℝ)^(14*k))
    {e : ℝ} (prior : ‖recordArray z - WithLp.toLp 2 (fun j : Fin (2^k) =>
      ((Pieces.schedule A W hW k s w).foldl (fun y p => FlatWalshNode.idealRow A p y) u) j.val)‖ ≤ e) :
    ‖recordArray (finish s z) - WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ (fun i => u i.val))‖ ≤
        1/(2:ℝ)^(55*k)+e := by
  let v := (Pieces.schedule A W hW k s w).foldl (fun y p => FlatWalshNode.idealRow A p y) u
  let a : EuclideanSpace ℂ (Fin (2^k)) := WithLp.toLp 2 (fun j : Fin (2^k) => v j.val)
  have exactTarget : finishIdeal k s a = WithLp.toLp 2
      (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ (fun i => u i.val)) := by
    apply PiLp.ext
    intro j
    exact (finishIdeal_at hs v j).trans
      (congrFun (Pieces.ideal_selected A W hA hW k s w hs u) j)
  rw [← exactTarget]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (finishIdeal k s (recordArray z)) _).trans
  apply add_le_add (finish_error55 s z guard)
  rwa [← map_sub,(finishIdeal k s).norm_map]

end
end PhysicalWalsh.Odd

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherProgram
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Conjugating the physical grouped Walsh pass by bit-position routing

The input controller supplies both orientations of the compact routing table.
The return table is parked throughout the forward routing and the grouped
Walsh pass. All three commands share the ordered-list record encoding.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code Space FixedPoint Controlled.Reflections

variable {I : Type}

theorem lift_words {k : ℕ} (x : Fin (2^k) → Record k) :
    Pieces.words (2^k) (lift x) = Odd.words x := by simp [Pieces.words_ofFn,Odd.words]

theorem beginCmd_run : ∃ C : ℕ, ∀ (x : Header × List Dusk.Pair) env,
    Fits.value env beginCmd 0 (send x) (send ((x.1.2.1,x.2),(x.1.1,x.1.2.2))) (C*(size x+1)) :=
  easy_prepare.choose_spec

theorem middleCmd_run : ∃ C : ℕ, ∀ (x : List Dusk.Pair × (Tally × Tally) × Table) env,
    Fits.value env middleCmd 0 (send x) (send ((x.2.1,x.1),x.2.2)) (C*(size x+1)) :=
  easy_middle.choose_spec

theorem restoreCmd_run : ∃ C : ℕ, ∀ (x : List Dusk.Pair × Table) env,
    Fits.value env restoreCmd 0 (send x) (send (x.2,x.1)) (C*(size x+1)) :=
  easy_restore.choose_spec
theorem table_volume {k : ℕ} (p : Equiv.Perm (Fin k)) : size (table p) ≤ 2*Odd.volume k := by
  refine (table_size p).trans ?_
  rw [pow_two,Odd.volume]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

theorem row_volume {k : ℕ} (x : Fin (2^k) → Record k) : size (Odd.words x) ≤ 400*Odd.volume k + 1 := by
  rw [← lift_words,Pieces.words_size]
  unfold Odd.volume componentBits; ring_nf; omega

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeIndex
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Coordinates of a physical nonterminal Walsh node -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode

theorem chart_symm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    ((chart a W s hl hd).symm ((g,b,t),u)).val = rowPos a s (g.val*W+b.val) u t := by
  change (t.val + s.suff * (KernelScaleLayout.rank u).val) +
    (axisSize a s*s.suff)*(b.val+W*g.val) = _
  unfold rowPos; ring

theorem laneChart_symm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : Fin (groups W s)) (t : Fin s.suff) (u : NodeAddress a s) :
    ((laneChart a W s hl).symm ((g,t),u)).val = rowPos a s g u t := by
  change (t.val+s.suff*(KernelScaleLayout.rank u).val)+(axisSize a s*s.suff)*g.val = _
  unfold rowPos; ring

theorem rowPos_local_lt (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (u : NodeAddress a s) (t : Fin s.suff) : rowPos a s 0 u t < PhysicalWalshNode.inner (a+1) s := by
  have h := (finProdFinEquiv ((KernelScaleLayout.rank u),t)).isLt
  change t.val+s.suff*(KernelScaleLayout.rank u).val < axisSize a s*s.suff at h
  rw [inner_eq a s hl]
  simpa [rowPos, Nat.add_comm, Nat.mul_comm] using h

theorem rowPos_block (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t = g*PhysicalWalshNode.inner (a+1) s + rowPos a s 0 u t := by
  rw [inner_eq a s hl]; unfold rowPos; ring

theorem rowPos_div (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t / PhysicalWalshNode.inner (a+1) s = g := by
  have p : 0 < PhysicalWalshNode.inner (a+1) s := Nat.mul_pos (by positivity) s.suff_pos
  rw [rowPos_block a s hl g, Nat.mul_comm g, Nat.mul_add_div p,
    Nat.div_eq_of_lt (rowPos_local_lt a s hl u t), Nat.add_zero]

theorem rowPos_mod (a : ℕ) (s : Shape) (hl : 0 < s.level)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t % PhysicalWalshNode.inner (a+1) s = rowPos a s 0 u t := by
  rw [rowPos_block a s hl g, Nat.mul_comm g, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (rowPos_local_lt a s hl u t)]

theorem unlane_chart (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    unlane (a+1) hW s x ((chart a W s hl hd).symm ((g,b,t),u)) = x b (rowPos a s g u t) := by
  rw [unlane, chart_symm_val]
  apply congrArg₂ x
  · apply Fin.ext
    change (rowPos a s (g.val*W+b.val) u t / PhysicalWalshNode.inner (a+1) s) % W = b.val
    rw [rowPos_div a s hl, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · rw [rowPos_div a s hl, rowPos_mod a s hl, Nat.mul_comm g.val W, Nat.mul_add_div hW,
      Nat.div_eq_of_lt b.isLt, Nat.add_zero, rowPos_block a s hl g.val]

theorem rowPos_suffix (a : ℕ) (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    rowPos a s g u t % s.suff = t.val ∧
      rowPos a s g u t / s.suff = g*axisSize a s + (KernelScaleLayout.rank u).val := by
  unfold rowPos
  rw [Nat.mul_comm _ s.suff, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt, Nat.mul_add_div s.suff_pos,
    Nat.div_eq_of_lt t.isLt, Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem coord_rowPos (a W : ℕ) (s : Shape) (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    (coords a W).coord s (rowPos a s g u t) = u := by
  change KernelScaleLayout.address a _ ((rowPos a s g u t / s.suff) % axisSize a s) = u
  rw [(rowPos_suffix a s g u t).2, Nat.mul_comm g, Nat.mul_add_mod,
    Nat.mod_eq_of_lt (KernelScaleLayout.rank u).isLt, KernelScaleLayout.address_rank]

theorem xorIndex_rowPos (a : ℕ) (gate : Fin (a+1) × Fin (a+1)) (s : Shape)
    (g : ℕ) (u : NodeAddress a s) (t : Fin s.suff) :
    xorIndex a gate s (rowPos a s g u t) =
      rowPos a s g (xorColumn gate ∘ u) t := by
  have h := coord_rowPos a 1 s g u t
  change KernelScaleLayout.coord a _ _ _ = u at h
  have pos : 0 < axisSize a s := by unfold axisSize; positivity
  change ((rowPos a s g u t / s.suff / axisSize a s * axisSize a s +
      (KernelScaleLayout.rank (xorColumn gate ∘ _)).val)*s.suff+rowPos a s g u t % s.suff) = _
  rw [h, (rowPos_suffix a s g u t).1, (rowPos_suffix a s g u t).2, Nat.mul_comm g,
    Nat.mul_add_div pos, Nat.div_eq_of_lt (KernelScaleLayout.rank u).isLt, Nat.add_zero]
  rfl

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_KernelScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean gain and numerical accuracy of a selected dyadic scale

The same gain bounds every active address and spectator copy. The truncation
error accounts for every complex record output in the bank.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace KernelScaleNorm
open IntegerMultiplication KernelPass
variable {q : ℕ} {ι : Type*} [Fintype ι]

private theorem norm_value_bound (a : Coefficient) : ‖(value a : ℂ)‖ ≤ (a.1.natAbs : ℝ) := by
  rw [value]
  push_cast
  simp only [norm_div, Complex.norm_intCast, norm_pow]
  rw [Complex.norm_ofNat, div_le_iff₀ (by positivity)]
  simpa using le_mul_of_one_le_right (abs_nonneg (a.1 : ℝ))
    (one_le_pow₀ (show 1 ≤ ‖(2:ℂ)‖ by norm_num) : 1 ≤ ‖(2:ℂ)‖^a.2)

theorem table_bound (t : (Fin q → ZMod 2) → Coefficient) (s : Fin q → ZMod 2) :
    ‖(value (t s) : ℂ)‖ ≤ gain t := by
  apply (norm_value_bound _).trans
  have hs := Finset.le_sup (f := fun j => (t j).1.natAbs) (Finset.mem_univ s)
  exact_mod_cast (show (t s).1.natAbs ≤ gain t by unfold gain; omega)

theorem gain_bound (t : (Fin q → ZMod 2) → Coefficient) (key : ι → Fin q → ZMod 2)
    (v : EuclideanSpace ℂ ι) : ‖action t key v‖ ≤ gain t * ‖v‖ := by
  apply euclidean_norm_le_mul_of_coordinates _ _ (by positivity)
  intro z
  change ‖(value (t (key z)) : ℂ) * v z‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (table_bound _ _) (norm_nonneg _)

private theorem raw_norm (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) (i : ι) :
    ‖(value (t (key i)) : ℂ) * Grid.toC (Grid.aspect (x i))‖ < (2:ℝ)^w := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (Grid.meaning p w ∘ x)
  have hs := (PiLp.norm_apply_le (action t key v) i).trans ((gain_bound t key v).trans
    (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)))
  change ‖(value (t (key i)) : ℂ) * (Grid.toC (Grid.aspect (x i)) / 2^p)‖ ≤ _ at hs
  rw [← mul_div_assoc, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)] at hs
  exact hs.trans_lt hw

theorem fits_of_norm (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) (i : ι) :
    KernelScaleRecord.fits (t (key i)) (x i) :=
  KernelScaleRecord.fits_of_norm _ _ (raw_norm p w t key x M hb hw i)

theorem round_scale_perturbed (p w : ℕ) (t : (Fin q → ZMod 2) → Coefficient)
    (key : ι → Fin q → ZMod 2) (x : ι → Dusk.Grain w) (u : EuclideanSpace ℂ ι) (M : ℝ)
    (hb : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ x) : EuclideanSpace ℂ ι)‖ ≤ M)
    (hw : (gain t : ℝ)*M*2^p < 2^w) :
    ‖WithLp.toLp 2 (fun z => Grid.meaning p w (KernelScaleRecord.rounded (t (key z)) (x z))) -
      action t key u‖ ≤ Real.sqrt (Fintype.card ι) * (2/(2:ℝ)^p) +
        gain t * ‖WithLp.toLp 2 (Grid.meaning p w ∘ x) - u‖ := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (Grid.meaning p w ∘ x)
  have sub : action t key v - action t key u = action t key (v-u) := by
    ext z
    exact (mul_sub _ _ _).symm
  apply (norm_sub_le_norm_sub_add_norm_sub _ (action t key v) _).trans
  apply add_le_add _ ((sub ▸ gain_bound t key (v-u)))
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro i
  exact KernelScaleRecord.error _ _ _ (raw_norm p w t key x M hb hw i)

end KernelScaleNorm

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridMixNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Cone.lookingZero _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy and headroom of the physical mix on a finite row of records -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass KernelPassMix Finset
open scoped BigOperators

variable {a i o : ℕ} {U F J : Type} [Fintype J]

theorem row_sums_le (c : Fin o → Fin i → Coefficient) (b : Fin o) :
    (∑ j, ‖(value (c b j) : ℂ)‖) ≤ (mixGain c : ℝ) := by
  calc
    _ ≤ ∑ j, ((c b j).1.natAbs : ℝ) := sum_le_sum fun j _ => by
      rw [value]
      push_cast
      simp only [norm_div, Complex.norm_intCast, norm_pow, Complex.norm_ofNat]
      rw [div_le_iff₀ (by positivity)]
      simpa using le_mul_of_one_le_right (abs_nonneg ((c b j).1 : ℝ))
        (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) : 1 ≤ (2:ℝ)^(c b j).2)
    _ ≤ _ := by
      exact_mod_cast (Finset.single_le_sum (f := fun b => ∑ j, (c b j).1.natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

theorem idealMixRow_gain (c : Fin o → Fin i → Coefficient) (v : Fin i → EuclideanSpace ℂ J)
    (M : ℝ) (hM : 0 ≤ M) (hv : ∀ j, ‖v j‖ ≤ M) (b : Fin o) :
    ‖idealMixRow c v b‖ ≤ mixGain c * M := by
  calc
    _ ≤ ∑ j, ‖(value (c b j) : ℂ) • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖(value (c b j) : ℂ)‖ * M := sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hv j) (norm_nonneg _)
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_sums_le c b) hM

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

private theorem entry_room (c : Fin o → Fin i → Coefficient) (p k : ℕ)
    (x : Fin i → Dusk.Grain k) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖Grid.meaning p k (x j)‖ ≤ M) (hw : (mixGain c : ℝ)*M*2^p < 2^k) (b : Fin o) :
    ‖Grid.toC (accum (c b) (Grid.aspect ∘ x)) / (2 : ℂ)^denom (c b)‖ < (2:ℝ)^k := by
  have e := accum_meaning (c b) p k x
  have h : ‖∑ j, (value (c b j) : ℂ) * Grid.meaning p k (x j)‖ ≤ mixGain c*M := by
    calc
      _ ≤ ∑ j, ‖(value (c b j) : ℂ) * Grid.meaning p k (x j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖(value (c b j) : ℂ)‖ * M := sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (row_sums_le c b) hM
  rw [← e, norm_div, norm_pow, Complex.norm_ofNat] at h
  exact ((div_le_iff₀ (by positivity)).mp h).trans_lt hw

/-- The decoded pointwise input bound enforces the actual compiler guard. -/
theorem mixFits_of_pointwise (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ z ∈ L.rows u, ∀ j, ‖Grid.meaning p (w u) (x j z)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) : mixFits L w c u x := by
  intro z hz b
  exact divA_fits _ _ _ (entry_room c p (w u) (fun j => x j z) M hM (hx z hz) hw b)

/-- A cover of the stored addresses transfers input row norms to the guard. -/
theorem mixFits_of_rows (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (cover : ∀ z ∈ L.rows u, ∃ j, select j = z)
    (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) : mixFits L w c u x := by
  apply mixFits_of_pointwise L w c p u x M hM _ hw
  intro z hz j
  obtain ⟨t,rfl⟩ := cover z hz
  exact (PiLp.norm_apply_le (decodeRow L w p u select (x j)) t).trans (hx j)

theorem mix_row_round (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (x : Rows (layout L w) u i) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) (b : Fin o) :
    ‖decodeRow L w p u select (mix L w c u x b) -
      idealMixRow c (fun j => decodeRow L w p u select (x j)) b‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) := by
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro t
  have he := round_error p _ (w u) _ (entry_room c p (w u) (fun j => x j (select t)) M hM
    (fun j => (PiLp.norm_apply_le (decodeRow L w p u select (x j)) t).trans (hx j)) hw b)
  rw [accum_meaning] at he
  simpa [decodeRow, idealMixRow, mix, rounded, PiLp.sub_apply] using he

/-- One physical mix step propagates the maximal input lane error and adds
one complex fixed-point truncation per selected record. -/
theorem mix_row_error (c : Fin o → Fin i → Coefficient) (p : ℕ)
    (u : U) (select : J → F) (x : Rows (layout L w) u i) (v : Fin i → EuclideanSpace ℂ J)
    (M E : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hx : ∀ j, ‖decodeRow L w p u select (x j)‖ ≤ M)
    (herr : ∀ j, ‖decodeRow L w p u select (x j) - v j‖ ≤ E)
    (hw : (mixGain c : ℝ)*M*2^p < 2^(w u)) (b : Fin o) :
    ‖decodeRow L w p u select (mix L w c u x b) - idealMixRow c v b‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) + mixGain c*E := by
  let z := fun j => decodeRow L w p u select (x j)
  have hs : idealMixRow c z b - idealMixRow c v b = idealMixRow c (fun j => z j-v j) b := by
    simp only [idealMixRow, smul_sub, sum_sub_distrib]
  calc
    _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ (idealMixRow c z b) _
    _ ≤ _ := add_le_add (mix_row_round L w c p u select x M hM hx hw b)
      (hs ▸ idealMixRow_gain c _ E hE herr b)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlan
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_fork _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_iterate _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.KernelScaleLayout.joinColumns_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded forward-error propagation through an arbitrary physical plan

The two operations interpret exactly the same syntax on record rows and ideal
rows. Serial evaluation checks the next guard on the actual rounded bank.
Parallel evaluation splits and concatenates banks in the compiler's order.
The factor depends only on the frozen template and its primitive gains.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh

open KernelPass

variable {A : ℕ} {U H R H' R' : Type}
variable {l : Layout U H R} {v : Layout U H' R'}

theorem numericalFactor_pos (cost : LeafFactor A) {i o} (p : Plan A i o) :
    0 < numericalFactor cost p := by
  induction p with
  | mix | xor | scale | child => exact Nat.zero_lt_succ _
  | seq _ _ hp _ => exact Nat.mul_pos hp (Nat.zero_lt_succ _)
  | parallel _ _ hp _ => exact hp.trans_le (le_max_left _ _)

variable (f : Ops A l) (g : Ops A v) (guards : Guards A l) (u : U)
    (rowSize : v.Row u → ℝ) (gap : l.Row u → v.Row u → ℝ)

/-- Local bounds at the leaves suffice for every reached record bank and
every output lane of the physical plan, including nested parallel branches. -/
theorem planNumericalStep (cost : LeafFactor A) {cap δ : ℝ} (hδ : 0 ≤ δ)
    (leaves : ∀ {i o} (p : Plan A i o), isLeaf p = true →
      NumericalStep f g guards u rowSize gap p (numericalFactor cost p) cap δ)
    {i o} (p : Plan A i o) :
    NumericalStep f g guards u rowSize gap p (numericalFactor cost p) cap δ := by
  induction p with
  | mix c => exact leaves _ rfl
  | xor c => exact leaves _ rfl
  | scale q t c => exact leaves _ rfl
  | child a => exact leaves _ rfl
  | seq p q ihp ihq =>
    intro x y B e hB he capBound bank
    let P : ℝ := numericalFactor cost p
    let Q : ℝ := numericalFactor cost q
    have hp : 1 ≤ P := by
      dsimp only [P]
      exact_mod_cast (show 1 ≤ numericalFactor cost p from numericalFactor_pos cost p)
    have hq : 1 ≤ Q := by
      dsimp only [Q]
      exact_mod_cast (show 1 ≤ numericalFactor cost q from numericalFactor_pos cost q)
    have pf : (numericalFactor cost (.seq p q) : ℝ) = P*(Q+1) := by simp [P,Q,numericalFactor]
    rw [pf] at capBound ⊢
    have ht : 0 ≤ B + e + δ := by linarith
    have hfac : Q ≤ P*(Q+1) := by nlinarith
    obtain ⟨rq,bq⟩ := ihq x y B e hB he ((mul_le_mul_of_nonneg_right hfac ht).trans capBound) bank
    have hnew : P*(Q*B + Q*(e+δ) + δ) ≤ cap := by
      calc
        _ ≤ P*((Q+1)*(B+e+δ)) := by gcongr; nlinarith
        _ = _ := (mul_assoc ..).symm
        _ ≤ _ := capBound
    obtain ⟨rp,bp⟩ := ihp _ _ _ _ (mul_nonneg (by linarith : 0 ≤ Q) hB)
      (mul_nonneg (by linarith : 0 ≤ Q) (by linarith : 0 ≤ e+δ)) hnew bq
    refine ⟨⟨rq,rp⟩,fun j => ⟨(bp j).1.trans ?_,(bp j).2.trans ?_⟩⟩
    · change P*(Q*B) ≤ P*(Q+1)*B
      rw [mul_assoc]
      gcongr
      nlinarith
    · change P*(Q*(e+δ)+δ) ≤ P*(Q+1)*(e+δ)
      rw [mul_assoc]
      gcongr
      nlinarith
  | @parallel i j o b p q ihp ihq =>
    intro x y B e hB he capBound bank
    let K : ℝ := numericalFactor cost (.parallel p q)
    have hp : (numericalFactor cost p : ℝ) ≤ K := by
      dsimp only [K,numericalFactor]
      exact_mod_cast (le_max_left (numericalFactor cost p) (numericalFactor cost q))
    have hq : (numericalFactor cost q : ℝ) ≤ K := by
      dsimp only [K,numericalFactor]
      exact_mod_cast (le_max_right (numericalFactor cost p) (numericalFactor cost q))
    have ht : 0 ≤ B + e + δ := by linarith
    obtain ⟨rp,bp⟩ := ihp (fun t => x (t.castAdd j)) (fun t => y (t.castAdd j)) B e hB he
      ((mul_le_mul_of_nonneg_right hp ht).trans capBound) (fun t => bank _)
    obtain ⟨rq,bq⟩ := ihq (fun t => x (t.natAdd i)) (fun t => y (t.natAdd i)) B e hB he
      ((mul_le_mul_of_nonneg_right hq ht).trans capBound) (fun t => bank _)
    refine ⟨⟨rp,rq⟩,Fin.addCases (fun t => ?_) (fun t => ?_)⟩
    · simp only [Ops.applyPlan, Fin.append_left]
      exact ⟨(bp t).1.trans (mul_le_mul_of_nonneg_right hp hB),
        (bp t).2.trans (mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ e+δ))⟩
    · simp only [Ops.applyPlan, Fin.append_right]
      exact ⟨(bq t).1.trans (mul_le_mul_of_nonneg_right hq hB),
        (bq t).2.trans (mul_le_mul_of_nonneg_right hq (by linarith : 0 ≤ e+δ))⟩

end PhysicalWalsh

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanNode
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The ideal row operations corresponding to the recursive evaluator

Each row is a physical ordinal function. Only its finite initial range belongs
to a packet. The numerical norm below reads exactly that range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication Code KernelPass PhysicalWalsh PhysicalWalshGrid

/-- The physical storage enumerates every finite ordinal of a lane exactly once. -/
theorem coords_rows {a W : ℕ} (s : Shape) (hl : 0 < s.level) :
    (coords a W).rows s = List.range (laneCount a W s) := by
  have he : (a+1)*(2*((a+1)^(s.level-1))) = grow (a+1) s.level := by
    rw [grow,Nat.mul_left_comm,← pow_succ',Nat.sub_add_cancel hl]
  change List.range (groups W s * (2^_ * s.suff)) = _
  rw [he]
  rfl

theorem atWidth_idealMix (a W : ℕ) (s : Shape) {i o}
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (c : Fin o → Fin i → Coefficient) (x : Rows idealLayout s i) (b : Fin o) :
    atWidth (laneCount a W s) ((idealOps a W child).mix c s x b) =
      idealMixRow c (fun j => atWidth (laneCount a W s) (x j)) b := by
  ext t
  simp [idealOps,atWidth,idealMixRow,smul_eq_mul]

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshUnlane
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Reassembling exact Walsh row banks in physical tape order -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode
noncomputable section

theorem idealLane_chart (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (x : IdealRow) (g : ℕ) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    idealLane (a+1) W s x b (rowPos a s g u t) = x (rowPos a s (g*W+b.val) u t) := by
  rw [idealLane, rowPos_div a s hl, rowPos_mod a s hl, rowPos_block a s hl (g*W+b.val)]

theorem idealUnlane_chart (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → IdealRow)
    (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    idealUnlane (a+1) hW s x ((chart a W s hl hd).symm ((g,b,t),u)) = x b (rowPos a s g u t) := by
  rw [idealUnlane, chart_symm_val]
  apply congrArg₂ x
  · apply Fin.ext
    change (rowPos a s (g.val*W+b.val) u t / PhysicalWalshNode.inner (a+1) s) % W = b.val
    rw [rowPos_div a s hl, Nat.mul_comm g.val W, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  · rw [rowPos_div a s hl, rowPos_mod a s hl, Nat.mul_comm g.val W, Nat.mul_add_div hW,
      Nat.div_eq_of_lt b.isLt, Nat.add_zero, rowPos_block a s hl g.val]

theorem idealRow_rowPos (a : ℕ) (s : Shape) (hl : 0 < s.level) (x : IdealRow)
    (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :
    idealRow (a+1) s x (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
        (KernelScaleLayout.rank u) * x (rowPos a s g u t) := by
  have width : grow (a+1) s.level = (a+1)*(2*(a+1)^(s.level-1)) := by
    unfold grow
    nth_rw 1 [← Nat.sub_add_cancel hl]
    rw [pow_succ]
    ring
  unfold idealRow
  rw [width]
  rw [rowPos, activeRow_at _ s.suff s.suff_pos]
  rw [← (KernelScaleLayout.addressEquiv a ((a+1)^(s.level-1))).symm.sum_comp]
  rfl

/-- A bank implementing the exact active-fiber Walsh matrix, once reassembled,
computes exactly the full node on every retained physical address. -/
theorem reassemble (a W : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : IdealRow) (bank : Fin W → IdealRow)
    (fiber : ∀ (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (z : NodeAddress a s),
      bank b (rowPos a s g.val z t) =
        ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z)
          (KernelScaleLayout.rank u) * idealLane (a+1) W s x b (rowPos a s g.val u t)) :
    atWidth (count (a+1) s) (idealUnlane (a+1) hW s bank) =
      atWidth (count (a+1) s) (idealRow (a+1) s x) := by
  ext n
  obtain ⟨⟨⟨g,b,t⟩,z⟩,rfl⟩ := (chart a W s hl hd).symm.surjective n
  change idealUnlane (a+1) hW s bank ((chart a W s hl hd).symm ((g,b,t),z)) =
    idealRow (a+1) s x ((chart a W s hl hd).symm ((g,b,t),z))
  rw [idealUnlane_chart, fiber, chart_symm_val, idealRow_rowPos _ _ hl]
  simp only [idealLane_chart a W s hl]

/-- The complete ideal node propagates any finite-prefix input perturbation
with gain one in the decoded Euclidean norm. -/
theorem idealRow_distance (A : ℕ) (s : Shape) (x y : IdealRow) :
    ‖atWidth (count A s) (idealRow A s x) - atWidth (count A s) (idealRow A s y)‖ =
      ‖atWidth (count A s) x - atWidth (count A s) y‖ := by
  rw [show atWidth (count A s) (idealRow A s x) = nodeIsometry A s (atWidth (count A s) x)
    from idealRow_isometry A s x, show atWidth (count A s) (idealRow A s y) =
      nodeIsometry A s (atWidth (count A s) y) from idealRow_isometry A s y, ← map_sub]
  exact (nodeIsometry A s).norm_map _

end
end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshLaneNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Euclidean norms of the physical split and reassembled Walsh banks -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode

private theorem regroup_pos {G B T U L : Type*} (e : L ≃ (G × T) × U) (g : G) (b : B) (t : T) (u : U) :
    (regroup e).symm (b,e.symm ((g,t),u)) = ((g,b,t),u) := by
  change (((e (e.symm ((g,t),u))).1.1,b,(e (e.symm ((g,t),u))).1.2),(e (e.symm ((g,t),u))).2) = _
  rw [e.apply_symm_apply]

private theorem bankChart_pos (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (g : Fin (groups W s)) (b : Fin W) (t : Fin s.suff) (u : NodeAddress a s) :
    (bankChart a W s hl hd).symm (b,(laneChart a W s hl).symm ((g,t),u)) =
      (chart a W s hl hd).symm ((g,b,t),u) := by
  exact congrArg (chart a W s hl hd).symm (regroup_pos (laneChart a W s hl) g b t u)

private theorem squared_lanes (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (x : EuclideanSpace ℂ (Fin (count (a+1) s))) (y : Fin W → EuclideanSpace ℂ (Fin (laneCount a W s)))
    (eqn : ∀ b i, x ((bankChart a W s hl hd).symm (b,i)) = y b i) :
    ‖x‖^2 = ∑ b, ‖y b‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [← (bankChart a W s hl hd).symm.sum_comp, Fintype.sum_prod_type]
  simp only [eqn]

/-- The Euclidean norm of any single physical lane is at most that of the
complete input row, for arbitrary complex values at the physical ordinals. -/
theorem idealLane_norm_le (a W : ℕ) (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref)
    (x : IdealRow) (b : Fin W) :
    ‖atWidth (laneCount a W s) (idealLane (a+1) W s x b)‖ ≤ ‖atWidth (count (a+1) s) x‖ := by
  let y (l : Fin W) := atWidth (laneCount a W s) (idealLane (a+1) W s x l)
  have cut := squared_lanes a W s hl hd (atWidth (count (a+1) s) x) y (by
    intro l i
    obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective i
    rw [bankChart_pos]
    change x ((chart a W s hl hd).symm ((g,l,t),u)) =
      idealLane (a+1) W s x l ((laneChart a W s hl).symm ((g,t),u))
    rw [chart_symm_val, laneChart_symm_val, idealLane_chart a W s hl])
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cut]
  exact Finset.single_le_sum (fun l _ => sq_nonneg ‖y l‖) (Finset.mem_univ b)

/-- The squared error after reassembly is exactly the sum of the squared
lane errors in the signed-record and ideal layouts. -/
theorem unlane_gap_sq (a W p : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s) (y : Fin W → IdealRow) :
    ‖atWidth (count (a+1) s) (meaningRow p (unlane (a+1) hW s x)) -
      atWidth (count (a+1) s) (idealUnlane (a+1) hW s y)‖^2 =
      ∑ b, (laneGap a W p s (x b) (y b))^2 := by
  apply squared_lanes a W s hl hd _ (fun b =>
    atWidth (laneCount a W s) (meaningRow p (x b)) - atWidth (laneCount a W s) (y b))
  intro b i
  obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective i
  rw [bankChart_pos]
  let l := (laneChart a W s hl).symm ((g,t),u)
  let j := (chart a W s hl hd).symm ((g,b,t),u)
  change IntegerMultiplication.Grid.meaning p s.w (unlane (a+1) hW s x j) -
    idealUnlane (a+1) hW s y j = IntegerMultiplication.Grid.meaning p s.w (x b l) - y b l
  unfold j l
  rw [unlane_chart, idealUnlane_chart, laneChart_symm_val]

/-- A uniform error allowance for each physical lane transfers to the
reassembled row. -/
theorem unlane_gap_le (a W p : ℕ) (hW : 0 < W) (s : Shape) (hl : 0 < s.level)
    (hd : W^s.level ∣ s.pref) (x : Fin W → Data s) (y : Fin W → IdealRow)
    (e : ℝ) (hgap : ∀ b, laneGap a W p s (x b) (y b) ≤ e) :
    ‖atWidth (count (a+1) s) (meaningRow p (unlane (a+1) hW s x)) -
      atWidth (count (a+1) s) (idealUnlane (a+1) hW s y)‖ ≤ (W:ℝ)*e := by
  let f (b : Fin W) := laneGap a W p s (x b) (y b)
  have hf (b : Fin W) : 0 ≤ f b := norm_nonneg _
  calc
    _ ≤ ∑ b, f b := by
      apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun b _ => hf b)).mp
      rw [unlane_gap_sq a W p hW s hl hd]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf b)
    _ ≤ ∑ _ : Fin W, e := Finset.sum_le_sum fun b _ => hgap b
    _ = _ := by simp

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshChildKernel
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.coefficient_value
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Packed selected addresses of a recursive Walsh child

A child transforms the two bits of its chosen lane in each column. All
other lanes are spectator coordinates shared by the input and output.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshKernel

open Finset Matrix KernelPass KernelScaleLayout

theorem laneBits_card (a h : ℕ) (j : Fin (a+1)) : (laneBits a h j).card = 2*h := by
  simp [laneBits, Nat.mul_comm]

private theorem slot_mem {a h : ℕ} (j l : Fin (a+1)) (v : Fin h × Fin 2) :
    slots a h (l,v) ∈ laneBits a h j ↔ l = j := by
  rw [laneBits, mem_map]
  constructor
  · rintro ⟨r,_,e⟩
    exact (congrArg Prod.fst ((slots a h).injective e)).symm
  · rintro rfl
    exact ⟨v, mem_univ _, rfl⟩

private theorem digit_eq (x y : ZMod 2) :
    decide (y = 1) = decide (x = 1) ↔ x = y := by
  have h : ∀ i j : Fin 2, decide (j = 1) = decide (i = 1) ↔ i = j := by decide
  exact h x y

private theorem off_lane {a h : ℕ} (j : Fin (a+1)) (y x : Addr (a+1) h) :
    BoxFin.offBits (laneBits a h j) (rank y) (rank x) ↔
      ∀ t l, l ≠ j → x t l = y t l := by
  constructor
  · intro hf t l hne
    funext b
    have hd := hf (slots a h (l,t,b)) (fun hm => hne ((slot_mem ..).mp hm))
    rw [testBit_rank, testBit_rank] at hd
    exact (digit_eq ..).mp hd
  · intro hf p hn
    obtain ⟨⟨l,t,b⟩,rfl⟩ := (slots a h).surjective p
    have hne := mt (slot_mem j l (t,b)).mpr hn
    rw [testBit_rank, testBit_rank, hf t l hne]

private theorem flat_on_fiber {n : ℕ} {s : Finset (Fin n)} (y x : Fin (2^n))
    (hs : BoxFin.offBits s y x) :
    BoxFin.flatWalsh s y x = ∏ b ∈ s, bitFactor (y.val.testBit b.val) (x.val.testBit b.val) := by
  classical
  simp only [BoxFin.flatWalsh, Matrix.of_apply, ite_eq_left hs, bitFactor, prod_mul_distrib,
    prod_const, Bool.and_eq_true]
  congr 1
  rw [← prod_filter]
  simp [BoxFin.physicalOverlap]

/-- Every dyadic entry of the child matrix is its selected Walsh entry at
the physically stored packed ordinals. -/
theorem packed_child_entry {a h : ℕ} (j : Fin (a+1)) (y x : Addr (a+1) h) :
    (∏ t, (childEntry j (y t) (x t) : ℂ)) =
      BoxFin.flatWalsh (laneBits a h j) (rank y) (rank x) := by
  classical
  by_cases hf : ∀ t l, l ≠ j → x t l = y t l
  · have off := (off_lane j y x).mpr hf
    rw [flat_on_fiber _ _ off, laneBits, prod_map, Fintype.prod_prod_type]
    apply prod_congr rfl
    intro t _
    rw [childEntry, ite_eq_left (hf t), bitPair]
    apply prod_congr rfl
    intro b _
    change _ = bitFactor ((KernelScaleLayout.rank y).val.testBit (slots a h (j,t,b)).val)
      ((KernelScaleLayout.rank x).val.testBit (slots a h (j,t,b)).val)
    rw [testBit_rank, testBit_rank]
  · have off := mt (off_lane j y x).mp hf
    simp only [BoxFin.flatWalsh, Matrix.of_apply, ite_eq_right off]
    push Not at hf
    obtain ⟨t,l,hl,hne⟩ := hf
    apply prod_eq_zero (mem_univ t)
    simp [childEntry, show ¬ ∀ b ≠ j, x t b = y t b from fun g => hne (g l hl)]

/-- The bit order inside an MSF lane is reversed in the packed ordinal's
ordinary low-to-high bit numbering. -/
theorem slots_val (a h : ℕ) (j : Fin (a+1)) (t : Fin h) (b : Fin 2) :
    (slots a h (j,t,b)).val = (a+1)*(2*h)-1-(j.val*(2*h)+(2*t.val+b.val)) := by
  simp [slots, Fin.rev, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]
  omega

/-- Any embedding of the contiguous bit window with the lane's offset has
exactly the child mask as its image. -/
theorem laneBits_eq_window (a h : ℕ) (j : Fin (a+1))
    (e : Fin (2*h) ↪ Fin ((a+1)*(2*h)))
    (he : ∀ p, (e p).val = (a-j.val)*(2*h) + p.val) : laneBits a h j = univ.map e := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨⟨t,b⟩,_,rfl⟩ := mem_map.mp hp
    change slots a h (j,t,b) ∈ univ.map e
    have hi : 2*t.val+b.val < 2*h := by omega
    let q : Fin (2*h) := ⟨2*h-1-(2*t.val+b.val), by omega⟩
    refine mem_map.mpr ⟨q, mem_univ _, Fin.ext ?_⟩
    rw [he, slots_val, Nat.succ_mul a (2*h)]
    have hs : (a-j.val)*(2*h) + j.val*(2*h) = a*(2*h) := by
      rw [← Nat.add_mul, show a-j.val+j.val = a by omega]
    dsimp only [q]
    omega
  · simp [laneBits_card]

/-- Spectator tests can recognize the child by one range comparison, for
both the empty lane and nonempty lanes. -/
theorem mem_laneBits_iff {a h : ℕ} (j : Fin (a+1)) (p : Fin ((a+1)*(2*h))) :
    p ∈ laneBits a h j ↔ (a-j.val)*(2*h) ≤ p.val ∧ p.val < (a-j.val)*(2*h) + 2*h := by
  let d := (a-j.val)*(2*h)
  have bound : d+2*h ≤ (a+1)*(2*h) := by
    rw [Nat.succ_mul a (2*h)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
  let e : Fin (2*h) ↪ Fin ((a+1)*(2*h)) :=
    ⟨fun q => ⟨d+q.val, by omega⟩, fun q r he => Fin.ext (by simpa using congrArg Fin.val he)⟩
  rw [laneBits_eq_window a h j e (fun _ => rfl), mem_map]
  change _ ↔ d ≤ p.val ∧ p.val < d+2*h
  constructor
  · rintro ⟨q,_,rfl⟩
    change d ≤ d+q.val ∧ d+q.val < d+2*h
    omega
  · rintro ⟨lo,hi⟩
    refine ⟨⟨p.val-d, by omega⟩, mem_univ _, Fin.ext ?_⟩
    change d+(p.val-d) = p.val
    omega

end FlatWalshKernel

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The selected-lane matrix executed by a contiguous recursive child -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open PhysicalWalshNode FlatWalshKernel FlatWalshWindow KernelScaleLayout

/-- Descending to one slot leaves its prefix and suffix spectators fixed.
The child in the physical ordinal layout therefore applies precisely the
selected-lane Walsh matrix in the full paired-column address space. -/
theorem idealRow_descend (a W : ℕ) (s : Shape) (j : Fin (a+1)) (g : ℕ) (t : Fin s.suff)
    (z : NodeAddress a s) (v : ℕ → ℂ) :
    idealRow (a+1) (descend (a+1) W j s) v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh (laneBits a ((a+1)^(s.level-1)) j) (rank z) (rank u) *
        v (rowPos a s g u t) := by
  classical
  let h := (a+1)^(s.level-1)
  let L := 2*h
  let n := (a+1)*L
  let P := j.val*L
  let d := (a-j.val)*L
  have width : P+L+d=n := by
    change j.val*L+L+(a-j.val)*L=(a+1)*L
    rw [← Nat.succ_mul, ← Nat.add_mul]
    congr 1; omega
  have fit : d+L ≤ n := by omega
  have eqBits : laneBits a h j = bits n L d fit := by
    ext p
    rw [mem_laneBits_iff, mem_bits]
  let K := BoxFin.flatWalsh (laneBits a h j)
  have ent p b y q c x : K (pack P L d n width ((p,b),y)) (pack P L d n width ((q,c),x)) =
      if p=q ∧ b=c then BoxFin.flatWalsh Finset.univ y x else 0 := by
    dsimp only [K]
    rw [eqBits, flatWalsh_window]
    have hy := pack_split P L d n width p b y
    have hx := pack_split P L d n width q c x
    have ey : middle L d (pack P L d n width ((p,b),y)) = y := Fin.ext hy.2.1
    have ex : middle L d (pack P L d n width ((q,c),x)) = x := Fin.ext hx.2.1
    simp only [hy.2.2, hx.2.2, hy.1, hx.1, ey, ex, Fin.val_inj]
  have run := activeRow_window P L d n width s.suff s.suff_pos g t v (rank z) K ent
  change activeRow L (2^(((a+1)-1-j.val)*L)*s.suff) v ((g*2^n+(rank z).val)*s.suff+t.val) = _
  rw [Nat.add_sub_cancel, run]
  exact ((addressEquiv a h).symm.sum_comp (fun u : Fin (2^n) =>
    K (rank z) u * v ((g*2^n+u.val)*s.suff+t.val))).symm

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodePlan
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.coefficient_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_coefficient _root_.OAI.Computability.NearSquareRoot.KernelComputableDyadic.value_ofCoefficient _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_collect _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_matrixTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_perRow _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_spectralTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.eval_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.oneRow_zero _root_.OAI.Computability.NearSquareRoot.KernelPass.lift_one _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Restricting a physical row plan to a kernel address fiber

The output at fixed spectator coordinates is the complex extension of
the plan's rational matrix. Sequential and parallel composition use
the same row ordering as the physical interpreter.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section

namespace FlatWalshNode

open IntegerMultiplication Matrix Finset PhysicalWalsh PhysicalWalshNode KernelPass

private theorem seqAt {A i j o h : ℕ} (p : Plan A j o) (q : Plan A i j) (x : Fin i → Addr A h → ℂ) :
    complexAt (p.seq q) h x = complexAt p h (complexAt q h x) := by
  simp [complexAt, Plan.eval, Matrix.map_mul, Matrix.mulVec_mulVec]

private theorem parallelAt {A i j o v h : ℕ} (p : Plan A i o) (q : Plan A j v)
    (x : Fin i → Addr A h → ℂ) (y : Fin j → Addr A h → ℂ) :
    complexAt (p.parallel q) h (Fin.append x y) = Fin.append (complexAt p h x) (complexAt q h y) := by
  classical
  funext b z
  refine Fin.addCases (fun left => ?_) (fun right => ?_) b <;>
    simp only [complexAt, Plan.eval, directSum, Function.curry_apply, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Fintype.sum_prod_type, Function.uncurry, Fin.append_left, Fin.append_right,
      Fin.addCases_left, Fin.addCases_right] <;>
    rw [Fin.sum_univ_add] <;> simp

private theorem xorTwice {A h : ℕ} (gate : Fin A × Fin A) (x : Addr A h) :
    xorColumn gate ∘ (xorColumn gate ∘ x) = x := by
  funext t i b
  by_cases hgate : gate.1 ≠ gate.2
  · by_cases htarget : i = gate.1
    · subst i
      have he (v : ZMod 2) : v+v = 0 := by fin_cases v <;> decide
      simp [Function.comp_def, xorColumn, hgate, hgate.symm, add_assoc, he]
    · simp [xorColumn, htarget]
  · simp [xorColumn,hgate]

private theorem xorAt {A h : ℕ} (gate : Fin A × Fin A) (x : Fin 1 → Addr A h → ℂ)
    (b : Fin 1) (y : Addr A h) :
    complexAt (.xor gate) h x b y = x 0 (xorColumn gate ∘ y) := by
  have eqv (v : Addr A h) : y = xorColumn gate ∘ v ↔ v = xorColumn gate ∘ y := by
    constructor <;> rintro rfl <;> exact (xorTwice gate _).symm
  classical
  simp [complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,eqv,apply_ite,ite_mul]

/-- A family of address locations for which physical lookup, routing, and
the recursive child preserve the fixed spectators. -/
theorem idealPlanFiber {a W : ℕ} (s : Shape) (h : ℕ)
    (loc : Addr (a+1) h → ℕ) (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (route : ∀ gate z, xorIndex a gate s (loc z) = loc (xorColumn gate ∘ z))
    (lookup : ∀ {q} (test : Column (a+1) → Fin q → ZMod 2) z,
      KernelScaleBank.signature (coords a W) test s (loc z) = ∑ t, test (z t))
    (rec : ∀ j (v : IdealRow) z, child j s v (loc z) =
      ∑ t : Addr (a+1) h, (↑(∏ n, childEntry j (z n) (t n)) : ℂ) * v (loc t))
    {i o : ℕ} (p : Plan (a+1) i o) (x : Fin i → IdealRow) :
    (fun j z => (idealOps a W child).applyPlan p s x j (loc z)) =
      complexAt p h (fun j z => x j (loc z)) := by
  classical
  induction p with
  | mix c =>
    funext b y
    simp [Ops.applyPlan,idealOps,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  | xor g =>
    funext b y
    simp [Ops.applyPlan,idealOps,route,xorAt]
  | scale q test table =>
    funext b y
    simp [Ops.applyPlan,idealOps,lookup,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,apply_ite,ite_mul]
  | child j =>
    funext b y
    simp [Ops.applyPlan,idealOps,rec,complexAt,Plan.eval,Matrix.map,Matrix.mulVec,dotProduct,Fintype.sum_prod_type]
  | seq p q ihp ihq =>
    rw [seqAt, ← ihq]
    exact ihp _
  | @parallel i j o v p q ihp ihq =>
    let u := fun b z => x b (loc z)
    let xl := fun b : Fin i => x (b.castAdd j)
    let xr := fun b : Fin j => x (b.natAdd i)
    have hs : Fin.append (fun b z => xl b (loc z)) (fun b z => xr b (loc z)) = u :=
      Fin.append_castAdd_natAdd (f := u)
    change _ = complexAt (p.parallel q) h u
    rw [← hs, parallelAt]
    funext b z
    refine Fin.addCases (fun left => ?_) (fun right => ?_) b <;>
      simp only [Ops.applyPlan, Fin.append_left, Fin.append_right]
    · exact congrFun (congrFun (ihp xl) left) z
    · exact congrFun (congrFun (ihq xr) right) z

/-- At a physical lane ordinal the scale signature and XOR routing already
preserve the spectators. Only the recursive child's local equation is needed. -/
theorem plan_on_rowPos {a W : ℕ} (s : Shape) (g : ℕ) (t : Fin s.suff)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (rec : ∀ axis v z, child axis s v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, (↑(∏ n, childEntry axis (z n) (u n)) : ℂ) * v (rowPos a s g u t))
    {i o : ℕ} (p : Plan (a+1) i o) (x : Fin i → IdealRow) :
    (fun j z => (idealOps a W child).applyPlan p s x j (rowPos a s g z t)) =
      complexAt p ((a+1)^(s.level-1)) (fun j z => x j (rowPos a s g z t)) :=
  idealPlanFiber s _ _ child (fun gate u => xorIndex_rowPos a gate s g u t)
    (fun test z => by simp only [KernelScaleBank.signature, coord_rowPos]; rfl) rec p x

/-- A certified plan performs an independent full active Walsh transform
in each physical lane and spectator fiber. -/
theorem correct_on_rowPos {a W : ℕ} (s : Shape) (g : ℕ) (t : Fin s.suff)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow)
    (rec : ∀ axis v z, child axis s v (rowPos a s g z t) =
      ∑ u : NodeAddress a s, (↑(∏ n, childEntry axis (z n) (u n)) : ℂ) * v (rowPos a s g u t))
    (p : Plan (a+1) W W) (hp : Correct p) (x : Fin W → IdealRow) (j : Fin W) (z : NodeAddress a s) :
    (idealOps a W child).applyPlan p s x j (rowPos a s g z t) =
      ∑ u : NodeAddress a s, BoxFin.flatWalsh Finset.univ (KernelScaleLayout.rank z) (KernelScaleLayout.rank u) *
        x j (rowPos a s g u t) := by
  classical
  have hr := congrFun (congrFun (plan_on_rowPos (W := W) s g t child rec p x) j) z
  change _ = complexAt p _ _ _ _ at hr
  rw [hr]
  rw [complexAt, hp _]
  simp [target, Matrix.map, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    apply_ite, ite_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, if_true]
  apply Finset.sum_congr rfl
  intro u _
  rw [← FlatWalshKernel.packed_entry]
  push_cast
  rfl

end FlatWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionFlatWalshNodeExact
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact semantics of an internal node of the recursive Walsh tape program -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace FlatWalshNode

open KernelPass PhysicalWalshNode

/-- Splitting the ordinal data into physical lanes, executing the ideal leaf
operations of the certified plan, and joining the lanes realizes one unitary
Walsh on precisely the active field, with its spectators in place. -/
theorem completeIdeal {a W : ℕ} (hW : 0 < W) (p : Plan (a+1) W W) (hp : Correct p)
    (s : Shape) (hl : 0 < s.level) (hd : W^s.level ∣ s.pref) (x : IdealRow) :
    atWidth (count (a+1) s) (idealUnlane (a+1) hW s
      ((idealOps a W (fun axis t => idealRow (a+1) (descend (a+1) W axis t))).applyPlan p s
        (idealLane (a+1) W s x))) = atWidth (count (a+1) s) (idealRow (a+1) s x) := by
  apply reassemble _ _ hW s hl hd
  intro g b t z
  apply correct_on_rowPos s g.val t _ _ p hp
  intro axis v u
  rw [idealRow_descend]
  apply Finset.sum_congr rfl
  intro z _
  exact congrArg (fun c : ℂ => c * v (rowPos a s g.val z t))
    (by simpa only [Rat.cast_prod] using (FlatWalshKernel.packed_child_entry axis u z).symm)

end FlatWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeAllowance
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Guarded budgets down the logarithmic recursive depth -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open Filter FixedPoint

theorem gridRoom (k : ℕ) : (2:ℝ)^(20*k)*2^fractionBits k < 2^componentBits k := by
  rw [← pow_add]
  exact (pow_lt_pow_right₀ (by norm_num : 1 < (2:ℝ))) (by unfold fractionBits componentBits; omega)

/-- The child headroom cannot exceed the global storage cap. -/
theorem nextCap_le {T R : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) : T/R-1 ≤ T := by
  have h := div_le_self hT hR
  linarith

theorem nextCap_child {T R M : ℝ} (hR : 0 < R) (h : M ≤ T/R-1) : R*(M+1) ≤ T := by
  rw [mul_comm, ← le_div_iff₀ hR]
  linarith

/-- Budgeting a complete template leaves one additional unit for its child's
own guard; this keeps the headroom recurrence multiplicative in the depth. -/
theorem nextCap_plan {T R C F M δ : ℝ} (hR : 0 < R) (hF : 0 ≤ F) (hM : 0 ≤ M)
    (hδ : δ ≤ 1) (hC : F+1 ≤ C) (h : R*C*(M+1) ≤ T) :
    F*(M+δ) ≤ T/R-1 := by
  have h1 : F*(M+δ)+1 ≤ C*(M+1) := by
    nlinarith [mul_nonneg hF (sub_nonneg.mpr hδ), mul_nonneg (sub_nonneg.mpr hC) hM]
  have h2 : C*(M+1) ≤ T/R := (le_div_iff₀ hR).mpr (by linarith only [h])
  linarith

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeChild
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Transferring the recursive numerical guarantee to a child instruction

The exact transform on the child's selected coordinates is an isometry. Its
error on its own decoded input is charged once. Previously accumulated input
error passes through with gain one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid FlatWalshNode

theorem child_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (s : Shape)
    (hs : 0 < s.level) (frac : ℕ) (axis : Fin (a+1)) {R T δ : ℝ}
    (hR : 0 < R) (hδ : 0 ≤ δ)
    (child : NodeAccurate hW plan frac (descend (a+1) W axis s) R T δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W (childIdeal a W)) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.child axis) 1 (T/R-1) δ := by
  intro x y B e _hB _he head ball
  let s' := descend (a+1) W axis s
  let x₀ : Data s' := x 0
  let y₀ : IdealRow := y 0
  have hn : count (a+1) s' = laneCount a W s := child_count s axis hs
  have size y' : ‖atWidth (count (a+1) s') y'‖ = ‖atWidth (laneCount a W s) y'‖ := by rw [hn]
  have dist x' y' : ‖atWidth (count (a+1) s') x' - atWidth (count (a+1) s') y'‖ =
      ‖atWidth (laneCount a W s) x' - atWidth (laneCount a W s) y'‖ := by rw [hn]
  have hm : ‖nodeValues (a+1) frac s' x₀‖ ≤ B+e := calc
    _ = ‖atWidth (laneCount a W s) (meaningRow frac x₀)‖ := size _
    _ ≤ _ := (norm_le_norm_sub_add _ (atWidth _ y₀)).trans <|
      (add_le_add (ball 0).2 (ball 0).1).trans_eq (add_comm ..)
  obtain ⟨good,rounding⟩ := child x₀ (B+e) hm (nextCap_child hR (by linarith))
  refine ⟨good,fun _ => ⟨?_,?_⟩⟩
  · change ‖atWidth (laneCount a W s) (idealRow (a+1) s' y₀)‖ ≤ 1*B
    calc
      _ = ‖atWidth (count (a+1) s') (idealRow (a+1) s' y₀)‖ := (size _).symm
      _ = ‖atWidth (count (a+1) s') y₀‖ :=
        (congrArg norm (idealRow_isometry (a+1) s' y₀)).trans ((nodeIsometry (a+1) s').norm_map _)
      _ ≤ 1*B := (size y₀).le.trans ((ball 0).1.trans_eq (one_mul B).symm)
  · change ‖atWidth (laneCount a W s) (meaningRow frac (run hW plan s' x₀)) -
      atWidth (laneCount a W s) (idealRow (a+1) s' y₀)‖ ≤ 1*(e+δ)
    apply (dist _ _).ge.trans
    apply (norm_sub_le_norm_sub_add_norm_sub _ (nodeTarget (a+1) frac s' x₀) _).trans
    have contract : ‖nodeTarget (a+1) frac s' x₀ -
        atWidth (count (a+1) s') (idealRow (a+1) s' y₀)‖ ≤ e :=
      (idealRow_distance (a+1) s' (meaningRow frac x₀) y₀).le.trans
        ((dist _ _).le.trans (ball 0).2)
    simpa only [s',nodeValues,one_mul,add_comm e δ] using add_le_add rounding contract

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanMix
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid

/-- A physical fixed-template mix checks its actual row accumulator guards
and propagates the errors of all lanes through the dyadic row sum. -/
theorem mix_numericalStep {a W i o : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (s : Shape) (hs : 0 < s.level) (frac : ℕ)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (c : Fin o → Fin i → Coefficient)
    {cap δ : ℝ} (hδ : 0 ≤ δ) (hcap : cap*2^frac < 2^s.w)
    (hround : Real.sqrt (laneCount a W s) * (2/2^frac) ≤ δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.mix c) ((mixGain c : ℝ)+1) cap δ := by
  intro x y B e hB he head ball
  let n := laneCount a W s
  let v := fun j => atWidth n (y j)
  let select := fun j : Fin n => j.val
  have cover : ∀ z ∈ (coords a W).rows s, ∃ j, select j=z := by
    rw [coords_rows s hs]
    exact fun z hz => ⟨⟨z,List.mem_range.mp hz⟩,rfl⟩
  have hM : 0 ≤ B+e := add_nonneg hB he
  have hm j : ‖decodeRow (coords a W) Shape.w frac s select (x j)‖ ≤ B+e := by
    exact (norm_le_norm_sub_add _ (v j)).trans ((add_le_add (ball j).2 (ball j).1).trans_eq (add_comm ..))
  have hgain : 0 ≤ (mixGain c : ℝ) := Nat.cast_nonneg _
  have room : (mixGain c : ℝ)*(B+e)*2^frac < 2^s.w := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (by positivity)) hcap
    exact le_trans (by nlinarith : (mixGain c:ℝ)*(B+e) ≤ (mixGain c+1)*(B+e+δ)) head
  constructor
  · exact mixFits_of_rows (coords a W) Shape.w c frac s select cover x (B+e) hM hm room
  · intro b
    have hn := idealMixRow_gain c v B hB (fun j => (ball j).1) b
    have er := mix_row_error (coords a W) Shape.w c frac s select x v (B+e) e hM he hm
      (fun j => (ball j).2) room b
    change laneSize a W s ((idealOps a W child).mix c s y b) ≤ _ ∧ _
    unfold laneSize
    rw [atWidth_idealMix]
    constructor
    · exact hn.trans (by nlinarith)
    · change ‖decodeRow (coords a W) Shape.w frac s select (mix (coords a W) Shape.w c s x b) -
          atWidth (laneCount a W s) ((idealOps a W child).mix c s y b)‖ ≤ _
      rw [atWidth_idealMix]
      rw [Fintype.card_fin] at er
      apply er.trans
      change Real.sqrt (laneCount a W s) * (2 / 2^frac) + (mixGain c : ℝ)*e ≤
        (mixGain c + 1)*(e+δ)
      nlinarith [mul_nonneg hgain hδ]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGridScaleNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Headroom and error for a physical dyadic scaling pass

Every selected entry uses the dyadic coefficient at its physical address signature.
The operator gain depends only on the finite coefficient table. The local error
accounts for one fixed-point rounding per selected complex record.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshGrid

open IntegerMultiplication PhysicalWalsh KernelPass

variable {a q : ℕ} {U F J : Type} [Fintype J]
variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

theorem idealScaleRow_gain (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (u : U) (select : J → F)
    (v : EuclideanSpace ℂ J) :
    ‖idealScaleRow L test table u select v‖ ≤ KernelScaleNorm.gain table * ‖v‖ :=
  KernelScaleNorm.gain_bound ..

/-- The norm of the decoded row bounds the accumulator for each stored address.
The selector may repeat addresses. -/
theorem scaleFits_of_row (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (p : ℕ) (u : U) (select : J → F)
    (cover : ∀ z ∈ L.rows u, ∃ j, select j = z) (x : (layout L w).Row u) (M : ℝ)
    (hx : ‖decodeRow L w p u select x‖ ≤ M)
    (hw : (KernelScaleNorm.gain table : ℝ)*M*2^p < 2^(w u)) :
    scaleFits L w test table u x := by
  intro z hz
  obtain ⟨j, rfl⟩ := cover z hz
  exact KernelScaleNorm.fits_of_norm p (w u) table (KernelScaleBank.signature L test u ∘ select)
    (x ∘ select) M hx hw j

/-- One truncation on each selected complex record and linear propagation of
the incoming row perturbation through the fixed diagonal map. -/
theorem scale_row_error (test : Column (a+1) → Fin q → ZMod 2)
    (table : (Fin q → ZMod 2) → Coefficient) (p : ℕ) (u : U) (select : J → F)
    (x : (layout L w).Row u) (v : EuclideanSpace ℂ J) (M E : ℝ)
    (hx : ‖decodeRow L w p u select x‖ ≤ M)
    (herr : ‖decodeRow L w p u select x - v‖ ≤ E)
    (hw : (KernelScaleNorm.gain table : ℝ)*M*2^p < 2^(w u)) :
    ‖decodeRow L w p u select (scale L w test table u x) - idealScaleRow L test table u select v‖ ≤
      Real.sqrt (Fintype.card J) * ((2:ℝ)/2^p) + KernelScaleNorm.gain table*E := by
  have h := KernelScaleNorm.round_scale_perturbed p (w u) table
    (KernelScaleBank.signature L test u ∘ select) (x ∘ select) v M hx hw
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg _)) _)

end PhysicalWalshGrid

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanScale
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical safety of the recursive plan's dyadic scale instruction

The positive-level header enumerates exactly the physical lane. Its decoded
norm controls every accumulator reaching the scale instruction. The same gain
bounds the ideal output and the propagated input error.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh PhysicalWalshGrid

theorem scale_numericalStep {a W q : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (s : Shape) (hl : 0 < s.level)
    (frac : ℕ) (cap δ : ℝ) (hδ : 0 ≤ δ) (room : cap*2^frac < 2^s.w)
    (fault : Real.sqrt (laneCount a W s) * ((2:ℝ)/2^frac) ≤ δ)
    (test : Column (a+1) → Fin q → ZMod 2) (table : (Fin q → ZMod 2) → Coefficient) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) (.scale q test table)
      ((KernelScaleNorm.gain table : ℝ) + 1) cap δ := by
  intro x y B e hB he hcap bank
  let slot : Fin (laneCount a W s) → ℕ := Fin.val
  let v := atWidth (laneCount a W s) (y 0)
  let g : ℝ := KernelScaleNorm.gain table
  have hg : 0 ≤ g := Nat.cast_nonneg _
  have cover : ∀ z ∈ (coords a W).rows s, ∃ j, slot j = z := by
    intro z hz
    rw [coords_rows s hl] at hz
    exact ⟨⟨z, List.mem_range.mp hz⟩, rfl⟩
  have hy : ‖v‖ ≤ B := (bank 0).1
  have hdiff : ‖decodeRow (coords a W) Shape.w frac s slot (x 0) - v‖ ≤ e := (bank 0).2
  have hx : ‖decodeRow (coords a W) Shape.w frac s slot (x 0)‖ ≤ B + e := by
    have h := norm_le_norm_sub_add (decodeRow (coords a W) Shape.w frac s slot (x 0)) v
    linarith
  change (g+1) * (B+e+δ) ≤ cap at hcap
  have fit : g*(B+e)*2^frac < 2^s.w := by
    have hgcap : g*(B+e) ≤ cap := by nlinarith [mul_nonneg hg hδ]
    exact (mul_le_mul_of_nonneg_right hgcap (by positivity)).trans_lt room
  refine ⟨scaleFits_of_row (coords a W) Shape.w test table frac s slot cover (x 0) (B+e) hx fit,
    fun j => ⟨?_, ?_⟩⟩
  · change ‖idealScaleRow (coords a W) test table s slot v‖ ≤ (g+1)*B
    exact (idealScaleRow_gain (coords a W) test table s slot v).trans
      ((mul_le_mul_of_nonneg_left hy hg).trans (by linarith))
  · change ‖decodeRow (coords a W) Shape.w frac s slot
        (scale (coords a W) Shape.w test table s (x 0)) -
      idealScaleRow (coords a W) test table s slot v‖ ≤ (g+1)*(e+δ)
    have step := scale_row_error (coords a W) Shape.w test table frac s slot
      (x 0) v (B+e) e hx hdiff fit
    simp only [Fintype.card_fin] at step
    apply step.trans
    change _ + g*e ≤ _
    nlinarith [mul_nonneg hg hδ]

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanXor
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Finite-lane isometry for the physical XOR instruction

The physical ordinal permutation fixes the spectator fields and changes the
active paired columns by an involution. Reindexing the finite row therefore
preserves its Euclidean norm and the error from an ideal row.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open KernelPass PhysicalWalsh FlatWalshNode
noncomputable section

theorem xorLanePerm_val (a W : ℕ) (s : Shape) (hl : 0 < s.level) (gate : Fin (a+1) × Fin (a+1))
    (j : Fin (laneCount a W s)) : (xorLanePerm a W s hl gate j).val = xorIndex a gate s j.val := by
  obtain ⟨⟨⟨g,t⟩,u⟩,rfl⟩ := (laneChart a W s hl).symm.surjective j
  let chart := laneChart a W s hl
  have he : xorLanePerm a W s hl gate (chart.symm ((g,t),u)) =
      chart.symm ((g,t),xorColumn gate ∘ u) := by
    change chart.symm ((Equiv.prodCongr (Equiv.refl _) (xorAddress a s gate))
      (chart (chart.symm ((g,t), u)))) = _
    rw [chart.apply_symm_apply]
    rfl
  calc
    _ = (chart.symm ((g,t),xorColumn gate ∘ u)).val := congrArg Fin.val he
    _ = rowPos a s g (xorColumn gate ∘ u) t :=
      laneChart_symm_val a W s hl g t _
    _ = _ := (xorIndex_rowPos a gate s g u t).symm.trans
      (congrArg (xorIndex a gate s) (laneChart_symm_val a W s hl g t u).symm)

private theorem atWidth_xorIndex (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (y : IdealRow) :
    atWidth (laneCount a W s) (y ∘ xorIndex a gate s) =
      xorLaneIsometry a W s hl gate (atWidth (laneCount a W s) y) := by
  ext j
  change y (xorIndex a gate s j.val) = y (xorLanePerm a W s hl gate j).val
  rw [xorLanePerm_val]

theorem laneSize_xor (a W : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (y : IdealRow) :
    laneSize a W s (y ∘ xorIndex a gate s) = laneSize a W s y := by
  simp only [laneSize, atWidth_xorIndex a W s hl, LinearIsometryEquiv.norm_map]

theorem laneGap_xor (a W p : ℕ) (s : Shape) (hl : 0 < s.level)
    (gate : Fin (a+1) × Fin (a+1)) (x : Data s) (y : IdealRow) :
    laneGap a W p s (xor a gate s x) (y ∘ xorIndex a gate s) = laneGap a W p s x y := by
  change ‖atWidth _ (meaningRow p x ∘ xorIndex a gate s) -
    atWidth _ (y ∘ xorIndex a gate s)‖ = _
  rw [atWidth_xorIndex a W s hl, atWidth_xorIndex a W s hl, ← map_sub, LinearIsometryEquiv.norm_map]
  rfl

theorem xor_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (child : Fin (a+1) → Shape → IdealRow → IdealRow) (s : Shape) (hl : 0 < s.level)
    (p : ℕ) (cap δ : ℝ) (hδ : 0 ≤ δ) (gate : Fin (a+1) × Fin (a+1)) :
    NumericalStep (nodeOps hW plan) (idealOps a W child) (nodeGuards hW plan)
      s (laneSize a W s) (laneGap a W p s) (.xor gate) 1 cap δ := by
  intro x y B e _ _ _ bank
  refine ⟨True.intro, fun _ => ?_⟩
  let yn : IdealRow := y 0
  let xn : Data s := x 0
  have b : laneSize a W s yn ≤ B ∧ laneGap a W p s xn yn ≤ e := bank 0
  constructor
  · exact ((laneSize_xor a W s hl gate yn).le.trans b.1).trans (by rw [one_mul])
  · exact ((laneGap_xor a W p s hl gate xn yn).le.trans b.2).trans
      (by rw [one_mul]; exact le_add_of_nonneg_right hδ)

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodePlanStep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # One recursive template with all of its actual guarded leaves -/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open KernelPass PhysicalWalsh PhysicalWalshGrid

theorem nodePlan_numericalStep {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (s : Shape) (hs : 0 < s.level) (frac : ℕ) {T R δ : ℝ}
    (hT : 0 ≤ T) (hR : 1 ≤ R) (hδ : 0 ≤ δ) (room : T*2^frac < 2^s.w)
    (fault : Real.sqrt (laneCount a W s) * ((2:ℝ)/2^frac) ≤ δ)
    (children : ∀ axis, NodeAccurate hW plan frac (descend (a+1) W axis s) R T δ) :
    NumericalStep (nodeOps hW plan) (idealOps a W (childIdeal a W)) (nodeGuards hW plan) s
      (laneSize a W s) (laneGap a W frac s) plan (templateFactor plan) (T/R-1) δ := by
  have hroom : (T/R-1)*2^frac < 2^s.w :=
    (mul_le_mul_of_nonneg_right (nextCap_le hT hR) (by positivity)).trans_lt room
  apply planNumericalStep _ _ _ _ _ _ coefficientFactor hδ
  intro i o t ht
  cases t with
  | mix c =>
    simpa only [numericalFactor,coefficientFactor,Nat.cast_add,Nat.cast_one] using
      mix_numericalStep hW plan s hs frac (childIdeal a W) c hδ hroom fault
  | xor g =>
    simpa only [numericalFactor,coefficientFactor,Nat.zero_add,Nat.cast_one] using
      xor_numericalStep hW plan (childIdeal a W) s hs frac (T/R-1) δ hδ g
  | scale q test table =>
    simpa only [numericalFactor,coefficientFactor,Nat.cast_add,Nat.cast_one] using
      scale_numericalStep hW plan (childIdeal a W) s hs frac (T/R-1) δ hδ hroom fault test table
  | child g =>
    simpa only [numericalFactor,coefficientFactor,Nat.zero_add,Nat.cast_one] using
      child_numericalStep hW plan s hs frac g (lt_of_lt_of_le zero_lt_one hR) hδ (children g)
  | seq _ _ | parallel _ _ => cases ht

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Unitary target and roundoff of the physical two-bit base

The split permutation sends an ordinal to its two-bit digit and a spectator
ordinal. On these addresses the ideal pass is the normalized four-point
Walsh matrix tensored with the identity on the spectator. This yields one
Euclidean error bound over all physical records and a sufficient global
headroom condition at the base call.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshBase

open Matrix Kronecker KernelPass IntegerMultiplication SynchronizedPadding PhysicalWalsh.ChildLanes

noncomputable section

private theorem inverse_record {P B w : ℕ} (x : Field P B w) (j : Fin 4) (q : Fin (P*B)) :
    recordAt x ((laneEquiv P 4 B).symm (j,q)) = x q.divNat j q.modNat := by
  have d {m k : ℕ} (a : Fin m) (b : Fin k) : (finProdFinEquiv (a,b)).divNat = a :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (a,b))
  have r {m k : ℕ} (a : Fin m) (b : Fin k) : (finProdFinEquiv (a,b)).modNat = b :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (a,b))
  simp only [recordAt, laneEquiv, Equiv.coe_fn_symm_mk, d, r]

theorem fieldKernel_apply {P B : ℕ} (v : Fin (P*4*B) → ℂ) (t : Fin (P*4*B)) :
    (fieldKernel P B *ᵥ v) t = ∑ j, (pairEntry (bits ((laneEquiv P 4 B t).1)) (bits j) : ℂ) *
      v ((laneEquiv P 4 B).symm (j,(laneEquiv P 4 B t).2)) := by
  rw [fieldKernel,submatrix_mulVec_equiv]
  simp only [Function.comp_apply,mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,
    one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true, if_true,
    digitKernel]

private theorem vector_apply {P B w : ℕ} (p : ℕ) (x : Field P B w) (j : Fin 4) (q : Fin (P*B)) :
    (fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) ((laneEquiv P 4 B).symm (j,q)) =
      ∑ a, (pairEntry (bits j) (bits a) : ℂ) * Grid.meaning p w (x q.divNat a q.modNat) := by
  rw [fieldKernel_apply]
  simp only [Equiv.apply_symm_apply,Function.comp_apply,inverse_record]

/-- One Euclidean norm test on the original row guarantees every two-bit
accumulation will fit when it is shifted back onto the tape. -/
theorem fitsField_of_norm {P B w : ℕ} (p : ℕ) (x : Field P B w) (M : ℝ)
    (hr : ‖(WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x) : EuclideanSpace ℂ _)‖ ≤ M)
    (hw : M*2^p < 2^w) : ∀ g b, FitsGroup (fun j => x g j b) := by
  intro g b j
  let q : Fin (P*B) := finProdFinEquiv (g,b)
  have eqb : (q.divNat,q.modNat) = (g,b) := finProdFinEquiv.symm_apply_apply _
  let v : EuclideanSpace ℂ (Fin (P*4*B)) := WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x)
  let T := matrixIsometry _ (field_unitary P B)
  have c := (PiLp.norm_apply_le (T v) ((laneEquiv P 4 B).symm (j,q))).trans ((T.norm_map v).le.trans hr)
  change ‖(fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) _‖ ≤ M at c
  have hqg : q.divNat = g := congrArg Prod.fst eqb
  have hqb : q.modNat = b := congrArg Prod.snd eqb
  rw [vector_apply,hqg,hqb] at c
  simp only [← coefficient_value] at c
  rw [← KernelPassMix.accum_meaning, norm_div, norm_pow, Complex.norm_ofNat, div_le_iff₀ (by positivity)] at c
  exact c.trans_lt hw

/-- Total physical row error. All `P*4*B` coordinates enter once. -/
theorem field_error {P B w : ℕ} (p : ℕ) (x : Field P B w) (fits : ∀ g b, FitsGroup (fun j => x g j b)) :
    ‖(WithLp.toLp 2 (Grid.meaning p w ∘ recordAt (applyField x)) : EuclideanSpace ℂ _) -
      matrixIsometry _ (field_unitary P B) (WithLp.toLp 2 (Grid.meaning p w ∘ recordAt x))‖ ≤
      Real.sqrt (Fintype.card (Fin (P*4*B))) * (2/(2:ℝ)^p) := by
  apply euclidean_norm_le_of_coordinates _ (by positivity)
  intro t
  obtain ⟨⟨j,q⟩,rfl⟩ := (laneEquiv P 4 B).symm.surjective t
  change ‖Grid.meaning p w (recordAt (applyField x) _) - (fieldKernel P B *ᵥ (Grid.meaning p w ∘ recordAt x)) _‖ ≤ _
  rw [inverse_record,vector_apply]
  exact entry_error p _ (fits _ _) _

end
end PhysicalWalshBase

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshNodeBaseNorm
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical stability at a terminal recursive Walsh node

The prefix and suffix fields select the physical records in the two-bit leaf.
All spectator copies contribute to the Euclidean norm. A headroom bound on
this finite row establishes the actual recursive guard and identifies the
stored tape records with the rounded arithmetic used by the recursion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open IntegerMultiplication PhysicalWalshBase SynchronizedPadding KernelPass
noncomputable section

/-- At a terminal node the two active bits leave exactly four slots between
the prefix and suffix spectators. -/
theorem count_base (A : ℕ) (s : Shape) (hl : s.level = 0) : count A s = baseSize s := by
  simp [count, inner, grow, hl, baseSize, Nat.mul_assoc]

private theorem fromOrdinal_at (s : Shape) (x : Data s) (t : Fin (baseSize s)) :
    recordAt (fromOrdinal (P := s.pref) (B := s.suff) x) t = x t.val := by
  change x ((t.val/s.suff/4*4+t.val/s.suff%4)*s.suff+t.val%s.suff) = x t.val
  rw [Nat.div_add_mod', Nat.div_add_mod']

private theorem field_base_at (s : Shape) (x : Data s) (t : Fin (baseSize s)) :
    recordAt (applyField (fromOrdinal (P := s.pref) (B := s.suff) x)) t = base s x t.val := rfl

/-- The headroom test controls the four accumulators of every spectator pair. -/
theorem baseGuard_of_norm (p : ℕ) (s : Shape) (x : Data s) (M : ℝ)
    (bound : ‖baseValues p s x‖ ≤ M) (room : M*2^p < 2^s.w) : baseGuard s x := by
  apply fitsField_of_norm p (fromOrdinal (P := s.pref) (B := s.suff) x) M _ room
  simpa only [Function.comp_def, fromOrdinal_at, baseValues] using bound

/-- The local roundoff is charged once per actual tape record, with unitary
propagation of the incoming perturbation. -/
theorem base_error (p : ℕ) (s : Shape) (x : Data s) (ideal : EuclideanSpace ℂ (Fin (baseSize s)))
    (fit : baseGuard s x) :
    ‖baseValues p s (base s x) - baseIsometry s ideal‖ ≤
      Real.sqrt (baseSize s) * (2/(2:ℝ)^p) + ‖baseValues p s x - ideal‖ := by
  have h := field_error p (fromOrdinal (P := s.pref) (B := s.suff) x) fit
  have localBound : ‖baseValues p s (base s x) - baseIsometry s (baseValues p s x)‖ ≤
      Real.sqrt (baseSize s) * (2/(2:ℝ)^p) := by
    simpa only [Function.comp_def, fromOrdinal_at, field_base_at, Fintype.card_fin, baseValues,
      baseIsometry] using h
  have stable : ‖baseIsometry s (baseValues p s x) - baseIsometry s ideal‖ = ‖baseValues p s x - ideal‖ := by
    rw [← map_sub, (baseIsometry s).norm_map]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (baseIsometry s (baseValues p s x)) _).trans
    (add_le_add localBound stable.le)

/-- This establishes `Good` and the Euclidean row error for the actual recursive
entry point when it reaches its two-bit base. -/
theorem run_base_stable {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (p : ℕ)
    (s : Shape) (hl : s.level = 0) (x : Data s) (ideal : EuclideanSpace ℂ (Fin (baseSize s)))
    (M : ℝ) (bound : ‖baseValues p s x‖ ≤ M) (room : M*2^p < 2^s.w) :
    Good hW plan s x ∧
      ‖baseValues p s (run hW plan s x) - baseIsometry s ideal‖ ≤
        Real.sqrt (baseSize s) * (2/(2:ℝ)^p) + ‖baseValues p s x - ideal‖ := by
  have fit := baseGuard_of_norm p s x M bound room
  constructor
  · simpa only [Good, hl, goodWith] using fit
  · rw [run_base hW plan s hl]
    exact base_error p s x ideal fit

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPlanBase
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FlatWalshNode.activeRow_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Exact flat Walsh target of a terminal node

The two-bit ordinal kernel has the standard normalized Walsh entries in its
little-endian digit order. Every spectator coordinate is preserved. Thus
the unitary used in the terminal roundoff proof is precisely the ideal row
operation used throughout the recursion.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

open Matrix KernelPass FlatWalshNode PhysicalWalshBase PhysicalWalsh.ChildLanes
noncomputable section

private theorem bits_testBit : ∀ (u : Fin 4) (j : Fin 2),
    decide (bits u j = 1) = u.val.testBit j.val := by decide

private theorem digitKernel_flat (u v : Fin 4) :
    (pairEntry (bits u) (bits v) : ℂ) =
      BoxFin.flatWalsh (Finset.univ : Finset (Fin 2)) u v := by
  rw [FlatWalshKernel.bitPair, FlatWalshKernel.fullFlat]
  simp only [bits_testBit]

private theorem baseInputPos (s : Shape) (t : Fin (baseSize s)) (j : Fin 4) :
    ((laneEquiv s.pref 4 s.suff).symm (j, (laneEquiv s.pref 4 s.suff t).2)).val =
      (t.val/s.suff/4*4+j.val)*s.suff+t.val%s.suff := by
  have e := finProdFinEquiv.symm_apply_apply (t.divNat.divNat, t.modNat)
  have d : (finProdFinEquiv (t.divNat.divNat,t.modNat)).divNat = t.divNat.divNat := congrArg Prod.fst e
  have r : (finProdFinEquiv (t.divNat.divNat,t.modNat)).modNat = t.modNat := congrArg Prod.snd e
  simp only [laneEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, d, r]
  change t.val%s.suff + s.suff*(j.val + 4*(t.val/s.suff/4)) = _
  ring

/-- The four-point base is the flat normalized Walsh map on the precise
physical ordinal interval, with both spectator fields intact. -/
theorem baseIsometry_idealRow (A : ℕ) (s : Shape) (hl : s.level = 0) (x : IdealRow) :
    baseIsometry s (atWidth (baseSize s) x) =
      atWidth (baseSize s) (idealRow A s x) := by
  apply WithLp.ofLp_injective
  funext t
  change (fieldKernel s.pref s.suff *ᵥ (fun j => x j.val)) t = activeRow (grow A s.level) s.suff x t.val
  rw [fieldKernel_apply, show grow A s.level = 2 by simp [grow,hl]]
  unfold activeRow
  apply Finset.sum_congr rfl
  intro j _
  rw [digitKernel_flat, baseInputPos]
  rfl

/-- At depth zero the actual recursive node satisfies its range guard and
approximates the recursion's global ideal row on all of its stored cells. -/
theorem run_base_ideal_error {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (frac : ℕ)
    (s : Shape) (hl : s.level = 0) (x : Data s) (M : ℝ)
    (bounded : ‖atWidth (count (a+1) s) (meaningRow frac x)‖ ≤ M)
    (room : M * 2^frac < 2^s.w) :
    Good hW plan s x ∧
      ‖atWidth (count (a+1) s) (meaningRow frac (run hW plan s x)) -
        atWidth (count (a+1) s) (idealRow (a+1) s (meaningRow frac x))‖ ≤
      Real.sqrt (count (a+1) s) * (2/(2:ℝ)^frac) := by
  rw [count_base _ _ hl] at bounded ⊢
  have h := run_base_stable hW plan frac s hl x (baseValues frac s x) M bounded room
  refine ⟨h.1, ?_⟩
  rw [← baseIsometry_idealRow _ _ hl]
  simpa only [atWidth, meaningRow, baseValues, sub_self, norm_zero, add_zero] using h.2

end
end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionNodeRecursion
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.IntegerMultiplication.Halo.meaningJ _root_.OAI.Computability.IntegerMultiplication.Morse.blend_l _root_.OAI.Computability.IntegerMultiplication.Morse.scroll_len _root_.OAI.Computability.IntegerMultiplication.Morse.szT _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The actual recursive node is ready and computes the normalized Walsh map

Induction is on the exponent of the selected piece. The template works on
the actual rounded banks produced by its preceding instructions. Its children
are complete normalized transforms, so earlier perturbations enter their
error budgets with coefficient one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

noncomputable section
namespace PhysicalWalshNode

open IntegerMultiplication KernelPass PhysicalWalsh FlatWalshNode

theorem run_accurate {a W : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W) (hp : Correct plan)
    (N frac : ℕ) (T δ : ℝ) (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (fault : Real.sqrt (N:ℝ)*((2:ℝ)/2^frac) ≤ δ) (s : Shape)
    (hd : W^s.level ∣ s.pref) (hN : count (a+1) s ≤ N) (room : T*2^frac < 2^s.w)
    (small : (recursionFactor plan:ℝ)^(s.level+1)*δ ≤ 1) :
    NodeAccurate hW plan frac s ((recursionFactor plan:ℝ)^(s.level+1))
      T ((recursionFactor plan:ℝ)^(s.level+1)*δ) := by
  let C : ℝ := recursionFactor plan
  let F : ℝ := templateFactor plan
  have hF : 0 ≤ F := Nat.cast_nonneg _
  have hCF : F+1 ≤ C := by
    change (templateFactor plan:ℝ)+1 ≤ (recursionFactor plan:ℝ)
    exact_mod_cast (show templateFactor plan+1 ≤ recursionFactor plan by unfold recursionFactor; nlinarith)
  have hC : 1 ≤ C := by linarith
  have hCW : (W:ℝ)*F ≤ C := by
    change (W:ℝ)*(templateFactor plan:ℝ) ≤ (recursionFactor plan:ℝ)
    exact_mod_cast (show W*templateFactor plan ≤ recursionFactor plan by unfold recursionFactor; nlinarith)
  generalize heq : s.level = h at *
  induction h generalizing s with
  | zero =>
    intro x M hm bound
    have hM : 0 ≤ M := (norm_nonneg _).trans hm
    have hmt : M ≤ T := by
      change C^(0+1)*(M+1) ≤ T at bound
      rw [pow_one] at bound
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) hM]
    obtain ⟨good,err⟩ := run_base_ideal_error hW plan frac s heq x M hm
      ((mul_le_mul_of_nonneg_right hmt (by positivity)).trans_lt room)
    refine ⟨good,err.trans ?_⟩
    change Real.sqrt (count (a+1) s) * _ ≤ C ^ (0+1) * δ
    have hsize := Real.sqrt_le_sqrt (show (count (a+1) s:ℝ) ≤ N by exact_mod_cast hN)
    exact ((mul_le_mul_of_nonneg_right hsize (by positivity)).trans fault).trans
      (by rw [pow_one]; exact le_mul_of_one_le_left hδ hC)
  | succ h ih =>
    let R := C^(h+1)
    have hR : 1 ≤ R := one_le_pow₀ hC
    have pos : 0 < s.level := by omega
    have hscale : R*C = C^(h+1+1) := (pow_succ ..).symm
    have hRC : R ≤ R*C := le_mul_of_one_le_right (by linarith) hC
    have hdiv : W^s.level ∣ s.pref := by simpa [heq] using hd
    have subsmall : R*δ ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right hRC hδ).trans
      simpa only [hscale] using small
    have hface := fun (axis : Fin (a+1)) => volume_split (W := W) s axis pos hdiv
    have hsub (axis : Fin (a+1)) : count (a+1) (descend (a+1) W axis s) ≤ count (a+1) s := by
      rw [← hface axis]
      exact Nat.le_mul_of_pos_left _ hW
    have hLane : laneCount a W s ≤ N := by
      let axis : Fin (a+1) := 0
      exact (child_count s axis pos ▸ hsub axis).trans hN
    have hflt : Real.sqrt (laneCount a W s)*((2:ℝ)/2^frac) ≤ R*δ := by
      apply (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show (laneCount a W s:ℝ) ≤ (N:ℝ) by exact_mod_cast hLane)) (by positivity)).trans
      exact fault.trans (le_mul_of_one_le_left hδ hR)
    have children axis : NodeAccurate hW plan frac (descend (a+1) W axis s) R T (R*δ) := by
      have depth : (descend (a+1) W axis s).level = h := by simp [descend,heq]
      have hcd := child_divisible s axis pos hdiv
      rw [depth] at hcd
      exact ih _ ((hsub axis).trans hN) room depth hcd subsmall
    have P := nodePlan_numericalStep hW plan s pos frac hT hR (mul_nonneg (by linarith) hδ) room hflt children
    intro x M hm bound
    have bound' : R*C*(M+1) ≤ T := by simpa only [hscale] using bound
    have hM : 0 ≤ M := (norm_nonneg _).trans hm
    let xs := lane (a+1) W s x
    let y := meaningRow frac x
    let ys := idealLane (a+1) W s y
    have bank : BankBall (l := PhysicalWalshGrid.layout (coords a W) Shape.w) (v := idealLayout) s (laneSize a W s) (laneGap a W frac s) xs ys M 0 := by
      intro b
      exact ⟨(idealLane_norm_le a W s pos hdiv y b).trans hm, by simp [xs,ys,y,laneGap,
        atWidth,meaningRow,lane,idealLane]⟩
    obtain ⟨ready,compare⟩ := P xs ys M 0 hM le_rfl (by
      simpa using nextCap_plan (lt_of_lt_of_le zero_lt_one hR) hF hM subsmall hCF bound') bank
    refine ⟨good_of_step hW plan pos ready, ?_⟩
    let recorded := (nodeOps hW plan).applyPlan plan s xs
    let ideal := (idealOps a W (childIdeal a W)).applyPlan plan s ys
    have gap b : laneGap a W frac s (recorded b) (ideal b) ≤ F*(R*δ) := by
      simpa using (compare b).2
    have output := unlane_gap_le a W frac hW s pos hdiv recorded ideal (F*(R*δ)) gap
    have eq := completeIdeal hW plan hp s pos hdiv y
    change atWidth _ (idealUnlane _ _ s ideal) = atWidth _ (idealRow _ s y) at eq
    rw [eq] at output
    rw [run_step hW plan s pos]
    apply output.trans
    change (W:ℝ)*(F*(R*δ)) ≤ C^(h+1+1)*δ
    rw [← hscale]
    nlinarith only [mul_le_mul_of_nonneg_right hCW (mul_nonneg (by linarith : 0 ≤ R) hδ)]

end PhysicalWalshNode

end

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionRecursiveWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.levelAt_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Accuracy of the executed recursive Walsh stages at the multiplication grid

A node may contain more than one padded input array. The bound permits up to
`2^(2*k)` entries. The initial transform norm bound is `2^(13*k)` while a
later node may receive norm up to `2^(17*k)`. The depth threshold depends
only on the fixed Walsh template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode
open Filter FixedPoint KernelPass PhysicalWalsh

private theorem paddedFault (k : ℕ) {D : ℝ} (hD : D ≤ (2:ℝ)^k) :
    D*((2:ℝ)^k * (2/2^fractionBits k)) ≤ 1/(2:ℝ)^(68*k) := by
  have he : fractionBits k = 68*k+k+k+1 := by unfold fractionBits; omega
  calc
    _ ≤ (2:ℝ)^k * ((2:ℝ)^k * (2/2^fractionBits k)) := by gcongr
    _ = _ := by rw [he,pow_succ,pow_add,pow_add]; field_simp

private theorem paddedRoom {k : ℕ} {D M : ℝ} (hk : 1 ≤ k) (hD : D ≤ (2:ℝ)^k)
    (hM : 0 ≤ M) (h : M ≤ (2:ℝ)^(17*k)) : D * (M+1) ≤ (2:ℝ)^(20*k) := by
  calc
    _ ≤ (2:ℝ)^k * ((2:ℝ)^(17*k)+1) := by gcongr
    _ ≤ (2:ℝ)^k * ((2:ℝ)^(17*k)*2) := by
      gcongr
      linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n := 17*k)]
    _ = (2:ℝ)^(k+17*k+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)

theorem run_good_of_allowance {a W k : ℕ} (hW : 0 < W) (plan : Plan (a+1) W W)
    (hp : Correct plan) (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k → (recursionFactor plan : ℝ)^(j+1) ≤ 2^k) :
    RunAccurateAt hW plan k := by
  intro s hw hd hdepth hvol x hx
  let δ := (2:ℝ)^k * (2/2^fractionBits k)
  have hD := allowance s.level hdepth
  have err := paddedFault k hD
  have small : (recursionFactor plan:ℝ)^(s.level+1)*δ ≤ 1 :=
    err.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))
  have fault : Real.sqrt ((2^(2*k):ℕ):ℝ) * ((2:ℝ)/2^fractionBits k) ≤ δ := by
    dsimp only [δ]
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm 2 k, pow_mul, Real.sqrt_sq (by positivity)]
  have step := run_accurate hW plan hp (2^(2*k)) (fractionBits k) (2^(20*k)) δ
    (by positivity) (by dsimp [δ] <;> positivity) fault s hd hvol (hw ▸ gridRoom k) small
  obtain ⟨good,close⟩ := step x _ le_rfl (paddedRoom hk hD (norm_nonneg _) hx)
  exact ⟨good,close.trans err⟩

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A computable working-range threshold for a recursive Walsh template

The input is a natural upper bound on the template's one-level growth factor.
Above the threshold every level reached at address width `k` has enough
rounding precision and the fanout padding exponent fits in half of `k`.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalshNode

private theorem square_le_pow {q : ℕ} (hq : 4 ≤ q) : q*q ≤ 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    rw [pow_succ]
    calc
      (q+1)*(q+1) ≤ 2*(q*q) := by nlinarith
      _ ≤ 2^q*2 := by omega

theorem precisionCutoff_pos (M : ℕ) : 0 < precisionCutoff M := Nat.pow_pos (by decide)

theorem half_budget_of_cutoff {M k : ℕ} (h : precisionCutoff M ≤ k) :
    (Nat.log 2 k+1)*M ≤ k/2 := by
  let q := Nat.log 2 k
  have hq : 4*(M+1) ≤ q := Nat.le_log_of_pow_le (by decide : 1<2) h
  have h4 : 4 ≤ q := by omega
  have hb : 2*((q+1)*M) ≤ q*q := by nlinarith [Nat.mul_le_mul_left q hq]
  have hk := (square_le_pow h4).trans (Nat.pow_log_le_self 2 (ne_of_gt ((precisionCutoff_pos M).trans_le h)))
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by dsimp only [q] at *; omega)

theorem depth_allowance_of_cutoff {C M k : ℕ} (hC : C ≤ M) (hk : precisionCutoff M ≤ k)
    (j : ℕ) (hj : 2^j ≤ k) : (C:ℝ)^(j+1) ≤ (2:ℝ)^k := by
  have hl := Nat.le_log_of_pow_le (by decide : 1<2) hj
  have hc : C ≤ 2^M := hC.trans (Nat.lt_two_pow_self (n:=M)).le
  have hExp : M*(j+1) ≤ k := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_right M (Nat.succ_le_succ hl)).trans
      ((half_budget_of_cutoff hk).trans (Nat.div_le_self k 2))
  exact_mod_cast (calc
    C^(j+1) ≤ (2^M)^(j+1) := Nat.pow_le_pow_left hc _
    _ ≤ 2^k := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) hExp)

theorem width_le_recursionFactor {a W : ℕ} (p : KernelPass.Plan (a+1) W W) :
    W ≤ recursionFactor p :=
  (Nat.le_add_right W 2).trans
    (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ (templateFactor p+1)))

end PhysicalWalshNode

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceBudget
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Compiling the rounded sweep at the individual piece rates

All levels operate on the same padded volume. The time sums their costs with
the exact multiplicities emitted by the schedule. The space takes the largest
single-piece area together with the polynomial-size geometry setup.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

/-- At a schedule entry, the node clock is the clock for that entry's level. -/
theorem stageClock_at (ha : 1 < a+1) (b : Root) (j : Fin (b.pieces (a:=a) hw).length)
    (calls : ℕ) (ρ B : ℝ) (L P : ℕ → ℝ) :
    let u := (b.pieces (a:=a) hw).get j
    pieceTimeBound (a+1) calls ρ B L P u = stageClock (a+1) W calls ρ B L P b.k b.s b.w u.level := by
  have geom := get_geometry hw ha b.k b.s b.w j
  simp only [pieceTimeBound,bitVolume,stageClock,sweepVolume,geom.1,geom.2.1]

/-- The common arena covers every scheduled node, including its level overhead. -/
theorem sweepArena_at (ha : 1 < a+1) (b : Root) (j : Fin (b.pieces (a:=a) hw).length)
    (c : ℝ) (P : ℕ → ℝ) (hP : ∀ w, 0 ≤ P w) :
    pieceSpaceBound (a+1) c P ((b.pieces (a:=a) hw).get j) ≤ sweepArena (a+1) W c P b.k b.s b.w := by
  let u := (b.pieces (a:=a) hw).get j
  have geom := get_geometry hw ha b.k b.s b.w j
  obtain ⟨z,t,eq⟩ := (mem_schedule hw b.k b.s b.w u).mp (List.get_mem _ j)
  have gap := offset_add_grow_le t.isLt
  have bits : z.val ≤ grow (a+1) z.val := z.val.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left ha z.val).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have small : u.level ≤ b.s := by rw [←eq]; change z.val ≤ _; omega
  apply le_trans _ (le_max_right ..)
  apply Nat.floor_mono
  change 2*c*((count (a+1) u : ℝ)*(u.w+1))+(u.level+1:ℝ)*P u.w ≤ _
  rw [show u.w=b.w from geom.1, show count (a+1) u=extent (a+1) W b.k b.s from geom.2.1]
  have hrs : (u.level:ℝ)+1 ≤ b.s+1 := by exact_mod_cast Nat.succ_le_succ small
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hrs (hP _))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveExtent
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Pointwise padding bounds from the selected and spectator bit counts -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace WalshPadding

theorem depth_le_log {A k s : ℕ} (hA : 2 ≤ A) (hk : 1 ≤ k) (hs : s ≤ k) :
    depth A s ≤ Nat.log 2 k := by
  have h : 2^(Nat.log A k) ≤ k :=
    (Nat.pow_le_pow_left hA _).trans (Nat.pow_log_le_self _ (by omega))
  exact (Nat.log_mono_right ((Nat.div_le_self s 2).trans hs)).trans (Nat.le_log_of_pow_le (by decide) h)

theorem batchModulus_le_pow_log {A k s : ℕ} (hA : 2 ≤ A) (hk : 1 ≤ k) (hs : s ≤ k) (W : ℕ) :
    W^(depth A s) ≤ 2^(Nat.log 2 k * W) := by
  calc
    W^(depth A s) ≤ (2^W)^(depth A s) := Nat.pow_le_pow_left W.lt_two_pow_self.le _
    _ = 2^(depth A s*W) := by rw [← pow_mul, mul_comm W]
    _ ≤ 2^(Nat.log 2 k*W) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right W (depth_le_log hA hk hs))

end WalshPadding

namespace PhysicalWalsh.Pieces

/-- A bound valid even with no spectator bits. The numerator may be padded
to a whole recursive batch, whose size is bounded separately. -/
theorem extent_le_of_log_budget {A W k s : ℕ} (hA : 2 ≤ A) (hW : 0 < W) (hk : 1 ≤ k)
    (hs : s ≤ k) (budget : Nat.log 2 k * W ≤ k) : extent A W k s ≤ 2^(2*k) := by
  let q := 2^(k-s)
  let M := W^WalshPadding.depth A s
  have hp : 0 < M := Nat.pow_pos hW
  have hm : M ≤ 2^k := (WalshPadding.batchModulus_le_pow_log hA hk hs W).trans
    (Nat.pow_le_pow_right (by decide) budget)
  have hceil : q ⌈/⌉ M ≤ q := (ceilDiv_le_iff_le_mul hp).mpr (Nat.le_mul_of_pos_left _ hp)
  calc
    extent A W k s ≤ (M*q)*2^s := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hceil)
    _ = M*2^k := by rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hs]
    _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ hm
    _ = 2^(2*k) := by rw [← pow_add,two_mul]

theorem extent_le_of_half_budget {A W k s : ℕ} (hA : 2 ≤ A) (hW : 0 < W) (hk : 1 ≤ k)
    (hs : s ≤ k) (budget : (Nat.log 2 k+1)*W ≤ k/2) : extent A W k s ≤ 2^(2*k) := by
  apply extent_le_of_log_budget hA hW hk hs
  rw [Nat.add_mul, one_mul] at budget
  omega

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceSize
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform size bounds for the rounded Walsh-piece trajectory

The degrees and fanout are fixed independently of the address width.
Every selected width up to the address width is admitted, including zero
and the choice in which every address bit is selected.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Filter Finset PhysicalWalshNode

/-- At most one even piece per pair of selected bits. -/
theorem schedule_length_le_half {A W : ℕ} (ha : 1 < A) (hw : 0 < W) (k s w : ℕ) :
    (schedule A W hw k s w).length ≤ s / 2 := by
  have h := Nat.ofDigits_digits A (s / 2)
  rw [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.sum_ofFn] at h
  change (∑ j : Fin (walshPieceDigits A s).length, (walshPieceDigits A s).get j * A^j.val) = s/2 at h
  rw [← h]
  simp only [schedule, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    List.length_ofFn, digit_eq_get ha]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))

theorem schedule_length_le {A W : ℕ} (ha : 1 < A) (hw : 0 < W) (k s w : ℕ) :
    (schedule A W hw k s w).length ≤ s :=
  (schedule_length_le_half ha hw k s w).trans (Nat.div_le_self ..)

/-- Every reached level has at most the selected width available for its
binary recursion. -/
theorem level_pow_le {A W : ℕ} (ha : 1 < A) (hw : 0 < W) {k s w : ℕ} {u : Shape}
    (hu : u ∈ schedule A W hw k s w) : 2^u.level ≤ s := by
  obtain ⟨j, t, rfl⟩ := (mem_schedule hw k s w u).mp hu
  have h := offset_add_grow_le t.isLt
  change _ + 2*A^j.val ≤ s at h
  exact (Nat.pow_le_pow_left (show 2 ≤ A from ha) j.val).trans (by omega)

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceTrajectory
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rounding along the generated list of even Walsh pieces

The numerical trajectory here is the same trajectory used by the physical
sweep. The prefix bound supplies each invocation's range hypothesis at its
actual rounded input and hence proves every reached representation guard.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode

noncomputable section

private theorem resize_at (A N : ℕ) (s : Shape) (hc : count A s = N) (x : IdealRow) :
    resizeIso A N s hc (atWidth N x) = atWidth N (idealRow A s x) := by
  subst N
  exact (idealRow_isometry A s x).symm

private theorem gap_transport {A p N w : ℕ} (s : Shape) (hw : s.w = w) (hn : count A s = N)
    (x : ℕ → Dusk.Grain w) (z : Data s) :
    ‖atWidth N (decoded p (castRow hw z)) -
        atWidth N (idealRow A s (decoded p x))‖ =
      ‖nodeValues A p s z - nodeTarget A p s (castRow hw.symm x)‖ := by
  subst w N
  rfl

private theorem initial_transport {A p N w : ℕ} (s : Shape) (hw : s.w = w) (hn : count A s = N)
    (x : ℕ → Dusk.Grain w) :
    ‖atWidth N (decoded p x)‖ = ‖nodeValues A p s (castRow hw.symm x)‖ := by
  subst w N
  rfl

/-- Total rounded error and reachability of every scheduled piece, starting
with the represented padded stream in its original ordinal order. -/
theorem trajectory_bound {a W : ℕ} (ha : 1 < a+1) (hw : 0 < W) (plan : Plan (a+1) W W)
    (b : Root) (p : ℕ) {δ R : ℝ} (hd : 0 ≤ δ)
    (hR : ‖atWidth (b.size (a:=a) (W:=W)) (decoded p b.row)‖ +
      (b.pieces (a:=a) hw).length*δ ≤ R)
    (localStep : ∀ j : Fin (b.pieces (a:=a) hw).length,
      let u := (b.pieces hw).get j
      let x := b.reached hw plan ha j
      ‖nodeValues (a+1) p u x‖ ≤ R →
        Good hw plan u x ∧ ‖nodeValues (a+1) p u (run hw plan u x) - nodeTarget (a+1) p u x‖ ≤ δ) :
    b.Feasible hw plan ha ∧
      ‖atWidth (b.size (a:=a) (W:=W)) (activeRow (2*(b.s/2)) (2^(b.s%2)) (decoded p b.row))‖ =
        ‖atWidth (b.size (a:=a) (W:=W)) (decoded p b.row)‖ ∧
      ‖atWidth (b.size (a:=a) (W:=W)) (decoded p (b.stage hw plan (b.pieces (a:=a) hw).length)) -
        atWidth (b.size (a:=a) (W:=W)) (activeRow (2*(b.s/2)) (2^(b.s%2)) (decoded p b.row))‖ ≤
        (b.pieces (a:=a) hw).length*δ := by
  let A := a+1
  let N := b.size (a:=a) (W:=W)
  let l := b.pieces (a:=a) hw
  let v (j : ℕ) := atWidth N (decoded p (b.stage hw plan j))
  have geo (j : Fin l.length) := get_geometry hw ha b.k b.s b.w j
  let U (j : ℕ) : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N) :=
    if h : j < l.length then (resizeIso A N (l.get ⟨j,h⟩) (geo ⟨j,h⟩).2.1).toLinearIsometry
    else LinearIsometry.id
  have step (j : ℕ) (hj : j < l.length) (h : ‖v j‖ ≤ R) :
      Good hw plan (l.get ⟨j,hj⟩) (b.reached hw plan ha ⟨j,hj⟩) ∧
      ‖v (j+1) - U j (v j)‖ ≤ δ := by
    let ix : Fin l.length := ⟨j,hj⟩
    let u := l.get ix
    have w : u.w=b.w := (geo ix).1
    have n : count A u=N := (geo ix).2.1
    have ent := initial_transport (p:=p) u w n (b.stage hw plan j)
    obtain ⟨hg,he⟩ := localStep ix (ent ▸ h)
    refine ⟨hg,?_⟩
    change ‖atWidth N (decoded p (trajectory hw plan l b.row (j+1))) - U j (v j)‖ ≤ δ
    rw [trajectory_succ hw plan l ix w]
    simp only [U, hj, ↓reduceDIte, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [show v j = atWidth N (decoded p (b.stage hw plan j)) from rfl, resize_at]
    exact (gap_transport (p:=p) u w n _ _).trans_le he
  have bounds := fun j (hj : j ≤ l.length) =>
    roundedLayerPrefix_bound U v l.length hd hR (fun n hn h => (step n hn h).2) (j:=j) hj
  have target (j : ℕ) (hj : j ≤ l.length) :
      exactLayerPrefix U (v 0) j = atWidth N
        ((l.take j).foldl (fun y s => idealRow A s y) (decoded p b.row)) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hl : j < l.length := by omega
      rw [exactLayerPrefix, ih (by omega), List.take_succ_eq_append_getElem hl,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [U, hl, ↓reduceDIte, LinearIsometryEquiv.coe_toLinearIsometry]
      exact resize_at ..
  refine ⟨fun j => (step j.val j.isLt (bounds j.val j.isLt.le).2).1, ?_, ?_⟩
  · have h := norm_exactLayerPrefix U (v 0) l.length
    rw [target _ le_rfl, List.take_length] at h
    simpa only [l,Root.pieces,A,ideal_even _ _ ha hw,v,Root.stage,trajectory] using h
  have h := (bounds l.length le_rfl).1
  rw [target _ le_rfl, List.take_length] at h
  simpa only [l, Root.pieces, A, ideal_even _ _ ha hw] using h

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionPieceEstimate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Admissibility and error of the executed even Walsh schedule

The template and plan are fixed before the grid width is chosen. The uniform
threshold works for all selected widths and all represented padded inputs
in the multiplication transform's working range.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

theorem even_accurate_of_bounds {a W k : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W)
    (hk : 1 ≤ k)
    (node : RunAccurateAt hw plan k) (volume : ∀ s ≤ k, extent (a+1) W k s ≤ 2^(2*k)) :
    EvenAccurateAt ha hw plan k := by
  intro s hs x b N start hin
  let l := b.pieces (a:=a) hw
  have hl : l.length ≤ k := (schedule_length_le ha hw k s _).trans hs
  have small : (l.length:ℝ) * (1/(2:ℝ)^(68*k)) ≤ 1/(2:ℝ)^(67*k) := by
    have hn : l.length ≤ 2^k := hl.trans (Nat.lt_two_pow_self (n:=k)).le
    have hn' : (l.length:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hn
    calc
      _ ≤ (2:ℝ)^k * (1/2^(68*k)) := mul_le_mul_of_nonneg_right hn' (by positivity)
      _ = _ := by rw [show 68*k=67*k+k by omega,pow_add]; field_simp
  have hR : ‖atWidth N start‖ + (l.length:ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
    have unit : 1/(2:ℝ)^(67*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    calc
      _ ≤ (2:ℝ)^(13*k)+1 := add_le_add hin (small.trans unit)
      _ ≤ (2:ℝ)^(13*k+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n:=13*k)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨fit,isom,gap⟩ := trajectory_bound ha hw plan b (fractionBits k) (by positivity) hR (by
    intro j u y ready
    have g := get_geometry hw ha k s (componentBits k) j
    exact node u g.1 g.2.2 ((level_pow_le ha hw (List.get_mem _ j)).trans hs)
      (g.2.1.trans_le (volume s hs)) y ready)
  exact ⟨fit,isom,gap.trans small⟩

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionGroupedAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.GatherProgram.lift_fin _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Numerical correctness of the physical grouped Walsh pass

The original records enter the same zero-padded root consumed by the
interpreter. Truncation is a contraction and the terminal pair pass is
unitary, so the two rounding budgets add in the original finite array.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces
open Matrix Filter IntegerMultiplication KernelPass PhysicalWalshNode FlatWalshNode FixedPoint

noncomputable section

private theorem pad_norm {k m : ℕ} (h : 2^k ≤ m) (x : ℕ → Record k) :
    ‖atWidth m (decoded (fractionBits k) (zeroAfter (2^k) x))‖ =
      ‖recordArray (fun j : Fin (2^k) => x j.val)‖ := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le h
  let v := recordArray (fun j : Fin (2^k) => x j.val)
  have eq : atWidth (2^k+e) (decoded (fractionBits k) (zeroAfter (2^k) x)) =
      WithLp.toLp 2 (Padding.extend (2^k+e) (fun j => v j)) := by
    apply PiLp.ext
    intro j
    change Grid.meaning _ _ (if j.val < 2^k then x j.val else 0) = _
    by_cases hj : j.val < 2^k
    · simp [Padding.extend,hj,v,recordArray,FixedPoint.value]
    · simp [Padding.extend,hj,Padding.meaning_zero]
  rw [eq]
  exact Padding.norm_extend _ _ v

private theorem budget {k : ℕ} (hk : 1 ≤ k) :
    1/(2:ℝ)^(55*k)+1/(2:ℝ)^(67*k) ≤ 1/(2:ℝ)^(50*k) := by
  have d (m : ℕ) (hm : 50*k+1 ≤ m) : 1/(2:ℝ)^m ≤ 1/(2:ℝ)^(50*k+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  refine (add_le_add (d _ (by omega)) (d _ (by omega))).trans_eq ?_
  rw [pow_succ]
  field_simp
  ring

theorem grouped_accurate_of_even {a W k : ℕ} (ha : 1<a+1) (hw : 0<W) (plan : Plan (a+1) W W)
    (hk : 1 ≤ k)
    (even : EvenAccurateAt ha hw plan k) :
    GroupedAccurateAt ha hw plan k := by
  intro s hs x hx
  let n := 2^k
  let m := extent (a+1) W k s
  have capacity : n ≤ m := by
    have h := Padding.total (a+1) hw hs
    exact (Nat.le_add_right _ _).trans_eq h
  let b := root k s x
  let u := decoded (fractionBits k) b.row
  let z := b.stage hw plan (b.pieces (a:=a) hw).length
  let zf := fun i : Fin n => z i.val
  let y := evenTarget s u
  have hn : ‖atWidth m u‖ = ‖recordArray (fun j : Fin n => x j.val)‖ := pad_norm capacity x
  obtain ⟨good,isom,err⟩ := even s hs b.row (hn.trans_le hx)
  have exactNorm : ‖atWidth n y‖ ≤ (2:ℝ)^(13*k) :=
    (Padding.norm_project capacity (atWidth m y)).trans ((isom.trans hn).trans_le hx)
  have prior : ‖recordArray zf - atWidth n y‖ ≤ 1/(2:ℝ)^(67*k) :=
    (Padding.project_error capacity (atWidth m (decoded (fractionBits k) z)) (atWidth m y)).trans err
  have guard : ‖recordArray zf‖ ≤ (2:ℝ)^(14*k) := by
    have unit : 1/(2:ℝ)^(67*k) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    calc
      _ ≤ ‖recordArray zf - atWidth n y‖ + ‖atWidth n y‖ := norm_le_norm_sub_add _ _
      _ ≤ 1+(2:ℝ)^(13*k) := add_le_add (prior.trans unit) exactNorm
      _ ≤ (2:ℝ)^(13*k+1) := by rw [pow_succ]; linarith [one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ)) (n:=13*k)]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  have h := Odd.complete_error (a+1) W ha hw hs (componentBits k) u zf guard
    (e:=1/(2:ℝ)^(67*k)) (by rw [ideal_even _ _ ha hw]; exact prior)
  have onPrefix : (fun i : Fin n => u i.val) = (fun i => FixedPoint.value k (x i.val)) := by
    funext i
    change Grid.meaning _ _ (zeroAfter (2^k) x i.val) = _
    simp [zeroAfter,show i.val < 2^k from i.isLt]
  rw [onPrefix] at h
  exact ⟨good,h.trans (budget hk)⟩

end
end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionEffectiveCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective admissibility and accuracy of the grouped Walsh transform

A single computable cutoff applies to every input, every selected width and
every node of the recursive computation using the specified template.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open KernelPass PhysicalWalshNode

theorem grouped_accurate_of_cutoff {a W M k : ℕ} (ha : 1 < a+1) (hw : 0 < W)
    (plan : Plan (a+1) W W) (hp : Correct plan) (hC : recursionFactor plan ≤ M)
    (hk : precisionCutoff M ≤ k) : GroupedAccurateAt ha hw plan k := by
  have pos := (precisionCutoff_pos M).trans_le hk
  have hW := (width_le_recursionFactor plan).trans hC
  have budget := (Nat.mul_le_mul_left (Nat.log 2 k+1) hW).trans (half_budget_of_cutoff hk)
  exact grouped_accurate_of_even ha hw plan pos (even_accurate_of_bounds ha hw plan pos
    (run_good_of_allowance hw plan hp pos (depth_allowance_of_cutoff hC hk))
    (fun _ hs => extent_le_of_half_budget ha hw pos hs budget))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedWalshLow
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The Walsh action on the low address bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix

theorem lowBits_eq_window {k s : ℕ} (hs : s ≤ k) :
    lowBits k s = FlatWalshWindow.bits k s 0 (by omega) := by
  ext p
  simp [FlatWalshWindow.mem_bits]

@[simp] theorem card_lowBits {k s : ℕ} (hs : s ≤ k) : (lowBits k s).card = s := by
  rw [lowBits_eq_window hs, FlatWalshWindow.bits, Finset.card_image_of_injective _ (Function.Embedding.injective _)]
  simp

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_SynchronizedGatherWalsh
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The physical Walsh pass after gathering its selected positions -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

open Matrix Finset
noncomputable section
variable {k : ℕ}

theorem offBits_image (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k)) (x y : Fin (2^k)) :
    offBits (bits.image p) (bitAddress p x) (bitAddress p y) ↔ offBits bits x y := by
  constructor
  · intro h i hi
    have hn : p i ∉ bits.image p := by simpa using hi
    simpa using h (p i) hn
  · intro h t ht
    obtain ⟨i,rfl⟩ := p.surjective t
    have hn : i ∉ bits := by simpa using ht
    simpa using h i hn

theorem physicalOverlap_image (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k)) (x y : Fin (2^k)) :
    physicalOverlap (bits.image p) (bitAddress p x) (bitAddress p y) = physicalOverlap bits x y := by
  unfold physicalOverlap
  rw [filter_image, card_image_of_injective _ p.injective]
  simp

/-- The matrix stays the same when the same permutation reorders the data bits
and the chosen Walsh positions. -/
theorem flatWalsh_image (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k)) :
    flatWalsh bits = (flatWalsh (bits.image p)).submatrix (bitAddress p) (bitAddress p) := by
  classical
  ext x y
  simp [flatWalsh, offBits_image, physicalOverlap_image, card_image_of_injective _ p.injective]

theorem gather_image (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k))
    (hp : ∀ i, (p i).val < bits.card ↔ i ∈ bits) :
    bits.image p = lowBits k bits.card := by
  ext j
  obtain ⟨i,rfl⟩ := p.surjective j
  simp [hp]

end
end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherAccuracy
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed-point accuracy of a Walsh pass on arbitrary selected address bits

The forward address permutation places the selected bits at the low end.
The inverse permutation restores the rounded records in original order;
both reindexings preserve Euclidean norm exactly.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open Matrix Filter IntegerMultiplication KernelPass FixedPoint

noncomputable section

private theorem norm_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : EuclideanSpace ℂ κ) :
    ‖(WithLp.toLp 2 ((fun j => v j) ∘ e) : EuclideanSpace ℂ ι)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (e.sum_comp (fun j => ‖v j‖^2))

/-- A grouped numerical certificate at this width also works after the two
physical address permutations, with exactly the same Euclidean tolerance. -/
theorem accurate_of_grouped {a W k : ℕ} (ha : 1 < a+1) (hw : 0 < W) (plan : Plan (a+1) W W)
    (grouped : ∀ (s : ℕ) (hs : s ≤ k) (z : ℕ → Record k),
      ‖recordArray (fun j : Fin (2^k) => z j.val)‖ ≤ (2:ℝ)^(13*k) →
      (Pieces.root k s z).Feasible hw plan ha ∧
      ‖recordArray (Pieces.result hw plan k s z) - WithLp.toLp 2
        (BoxFin.flatWalsh (FlatWalshWindow.bits k s 0 (by omega)) *ᵥ
          (fun i => FixedPoint.value k (z i.val)))‖ ≤ 1/(2:ℝ)^(50*k)) :
    ∀ (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k)), (∀ i, (p i).val < bits.card ↔ i ∈ bits) →
    ∀ x : Fin (2^k) → Record k, ‖recordArray x‖ ≤ (2:ℝ)^(13*k) →
      (Pieces.root k bits.card (lift (gatherInput p x))).Feasible hw plan ha ∧
      ‖recordArray (gatherResult hw plan bits p x) - WithLp.toLp 2
        (BoxFin.flatWalsh bits *ᵥ (fun i => FixedPoint.value k (x i)))‖ ≤ 1/(2:ℝ)^(50*k) := by
  intro bits p hp x hx
  have hs : bits.card ≤ k := by simpa using bits.card_le_univ
  let e := BoxFin.bitAddress p
  let y := gatherInput p x
  have norm : ‖recordArray y‖ = ‖recordArray x‖ := norm_reindex e.symm (recordArray x)
  obtain ⟨good,err⟩ := grouped bits.card hs (lift y) (by simpa only [lift_fin] using norm.trans_le hx)
  refine ⟨good,?_⟩
  simp only [lift_fin] at err
  let M := BoxFin.flatWalsh (FlatWalshWindow.bits k bits.card 0 (by omega))
  let v := M *ᵥ (fun j => FixedPoint.value k (y j))
  have target : BoxFin.flatWalsh bits *ᵥ (fun j => FixedPoint.value k (x j)) = v ∘ e := by
    rw [BoxFin.flatWalsh_image bits p,BoxFin.gather_image bits p hp,BoxFin.lowBits_eq_window hs,
      submatrix_mulVec_equiv]
    rfl
  rw [target]
  exact (norm_reindex e (recordArray (Pieces.result hw plan k bits.card (lift y)) - WithLp.toLp 2 v)).le.trans err


/-- A primitive recursive cutoff in the plan's explicit growth majorant
supplies both reachability and accuracy after arbitrary bit regrouping. -/
theorem accurate_of_cutoff {a W k M : ℕ} (ha : 1 < a+1) (hw : 0 < W) (plan : Plan (a+1) W W)
    (hplan : Correct plan) (hc : PhysicalWalshNode.recursionFactor plan ≤ M)
    (hk : PhysicalWalshNode.precisionCutoff M ≤ k) :
    ∀ (bits : Finset (Fin k)) (p : Equiv.Perm (Fin k)), (∀ i, (p i).val < bits.card ↔ i ∈ bits) →
    ∀ x : Fin (2^k) → Record k, ‖recordArray x‖ ≤ (2:ℝ)^(13*k) →
      (Pieces.root k bits.card (lift (gatherInput p x))).Feasible hw plan ha ∧
      ‖recordArray (gatherResult hw plan bits p x) - WithLp.toLp 2
        (BoxFin.flatWalsh bits *ᵥ (fun i => FixedPoint.value k (x i)))‖ ≤ 1/(2:ℝ)^(50*k) :=
  accurate_of_grouped ha hw plan (Pieces.grouped_accurate_of_cutoff ha hw plan hplan hc hk)

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherPermutation
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Stable gathering of selected binary coordinate positions

The mask is given in increasing bit position. Positions with a true mask bit
fill the low part of the gathered address, preserving their order, and the
remaining positions fill the high part in their original order.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherMask

theorem low_iff (mask : List Bool) (i : Fin mask.length) :
    (perm mask i).val < mask.count true ↔ mask.get i = true := by
  cases h : mask.get i with
  | false => rw [forward_rank,h]; simp
  | true =>
    have mem : i ∈ (List.finRange mask.length).filter mask.get :=
      List.mem_filter.mpr ⟨List.mem_finRange i,h⟩
    have bound := List.idxOf_lt_length_of_mem mem
    rw [true_count,mask_eq] at bound
    simpa only [Bool.true_eq, iff_true, forward_idxOf,order,List.idxOf_append_of_mem mem] using bound

end PhysicalWalsh.GatherMask

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGatherFinite
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical gather controls for finite sets of address bits -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

variable {k : ℕ}

/-- Exactly the selected positions are placed in the low field. -/
theorem gatherPerm_low (bits : Finset (Fin k)) (i : Fin k) : (gatherPerm bits i).val < bits.card ↔ i ∈ bits := by
  let j := (finCongr (flags_length bits)).symm i
  have h := GatherMask.low_iff (flags bits) j
  rw [flags_count] at h
  change (GatherMask.perm (flags bits) j).val < bits.card ↔ i ∈ bits
  rw [h]
  simp [flags,j,List.get_eq_getElem]
  rfl

private theorem control_cast {n m : ℕ} (h : n = m) (c : ℕ) (p : Equiv.Perm (Fin n)) :
    control c ((finCongr h).permCongr p) = control c p := by
  subst m
  rfl

/-- The encoded control packet is the literal output of the mask scanner. -/
theorem control_eq (bits : Finset (Fin k)) : control bits.card (gatherPerm bits) =
    control ((flags bits).count true) (GatherMask.perm (flags bits)) := by
  rw [flags_count, gatherPerm,control_cast]

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceClock
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Absorbing finitely many exceptional Walsh widths in a uniform clock

A small outer width admits only finitely many selector counts and fixed-point
widths. The encoded sweep cost depends on these three integers. Its value on
all exceptional rows is consequently covered by one machine constant.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Filter

private theorem bounded_cube (f : ℕ → ℕ → ℕ → ℕ) (x y z : ℕ) :
    ∃ M : ℕ, ∀ k ≤ x, ∀ s ≤ y, ∀ w ≤ z, f k s w ≤ M := by
  let last k s := (Finset.Iic z).sup (f k s)
  let middle k := (Finset.Iic y).sup (last k)
  refine ⟨(Finset.Iic x).sup middle,fun k hk s hs w hw => ?_⟩
  exact (Finset.le_sup (f := f k s) (Finset.mem_Iic.mpr hw)).trans
    ((Finset.le_sup (f := last k) (Finset.mem_Iic.mpr hs)).trans
      (Finset.le_sup (f := middle) (Finset.mem_Iic.mpr hk)))

theorem absorb_small_widths {I : Type*} (b : I → Root) (cost : ℕ → ℕ → ℕ → ℕ) (meter : ℕ → ℝ)
    (positive : ∀ k, 0 ≤ meter k) {g R E : ℝ} (hg : 0 ≤ g) (hR : 0 ≤ R)
    (sparse : ∀ i, ((b i).s:ℝ) ≤ g*(b i).k/Real.log (2+(b i).k))
    (width : ∀ i, ((b i).w:ℝ) ≤ R*((b i).k+1))
    (large : ∀ᶠ k : ℕ in atTop, ∀ i, (b i).k=k → (cost k (b i).s (b i).w:ℝ) ≤ E*meter k) :
    ∃ C : ℕ, ∀ i, cost (b i).k (b i).s (b i).w+1 ≤ C*(⌈meter (b i).k⌉₊+1) := by
  obtain ⟨K,suff⟩ := Filter.eventually_atTop.mp large
  obtain ⟨M,small⟩ := bounded_cube cost K ⌈g*K/Real.log 2⌉₊ ⌈R*((K:ℝ)+1)⌉₊
  let D := max (⌈E⌉₊+1) (M+1)
  refine ⟨D,fun i => ?_⟩
  by_cases hi : K ≤ (b i).k
  · have realBound := (suff _ hi i rfl).trans <| mul_le_mul (Nat.le_ceil E) (Nat.le_ceil (meter (b i).k))
        (positive _) (Nat.cast_nonneg _)
    have h : cost (b i).k (b i).s (b i).w ≤ ⌈E⌉₊*⌈meter (b i).k⌉₊ := by exact_mod_cast realBound
    have coeff : ⌈E⌉₊+1 ≤ D := le_max_left ..
    apply le_trans _ (Nat.mul_le_mul_right _ coeff)
    rw [Nat.succ_mul,Nat.mul_succ]; omega
  · have hk : (b i).k ≤ K := by omega
    have hr : ((b i).k:ℝ) ≤ K := by exact_mod_cast hk
    have hpos := Real.log_pos (by norm_num : (1:ℝ)<2)
    have hl : Real.log 2 ≤ Real.log (2+((b i).k:ℝ)) := Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α:=ℝ) (b i).k])
    have hs := (((sparse i).trans (div_le_div_of_nonneg_left (mul_nonneg hg (Nat.cast_nonneg _)) hpos hl)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hr hg) hpos.le)).trans (Nat.le_ceil _)
    have hw := ((width i).trans (mul_le_mul_of_nonneg_left (add_le_add hr (le_refl (1:ℝ))) hR)).trans (Nat.le_ceil _)
    have low := small (b i).k hk (b i).s (by exact_mod_cast hs) (b i).w (by exact_mod_cast hw)
    exact (Nat.succ_le_succ low).trans ((le_max_right ..).trans (Nat.le_mul_of_pos_right D (Nat.succ_pos _)))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse-width bounds for the physical even-piece sweep

Every bank scan is charged at its digit multiplicity. The stage clocks, the
reused arena, the polynomial controller setup and the final store all enter
the same estimates as in the physical program.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open Filter Finset

private theorem eventually_poly (d : ℕ) : ∀ᶠ k : ℕ in atTop, (k:ℝ)^d ≤ (2:ℝ)^k := by
  filter_upwards [WalshPadding.eventually_pow_le_two_pow_half d] with k hk
  exact_mod_cast hk.trans (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 2))

private theorem volume_le {A W k s w : ℕ} {R : ℝ} (hk : (1:ℝ) ≤ k) (ww : (w:ℝ) ≤ R*k)
    (extentBound : (extent A W k s : ℝ) ≤ 2*(2:ℝ)^k) :
    sweepVolume A W k s w ≤ (2*(R+1))*((2:ℝ)^k*k) := by
  unfold sweepVolume
  calc
    _ ≤ (2*(2:ℝ)^k)*((R+1)*k) := mul_le_mul extentBound (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

/-- The compact header and the greatest visited address both fit this space
bound, including the one-cell reserve for a sequential call. -/
theorem eventually_sweepSpaceRate {A W C d q : ℕ} {c R Q g : ℝ} {P : ℕ → ℝ}
    (hA : 1 < A) (hW : 0 < W) (hc : 0 ≤ c) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hg : 0 < g) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ k : ℕ in atTop, ∀ s w : ℕ,
      (s:ℝ) ≤ g*k/Real.log (2+k) → (w:ℝ) ≤ R*k → 0 ≤ P w → P w ≤ Q*(k:ℝ)^q →
      (sweepSpace A W c P C d k s w:ℝ)+1 ≤ S*(2:ℝ)^k*k := by
  let D := (C:ℝ)*(R+3)^d
  let M := (8*(R+2)+1)+(4*c*(R+1)+2*Q)
  refine ⟨D+M+1,by dsimp [D,M] <;> positivity,?_⟩
  filter_upwards [eventually_poly d, eventually_poly q, WalshPadding.eventually_twice_selected_le g hg,
    WalshPadding.eventually_paddedRows_bound hA hW g hg, eventually_ge_atTop 1] with k hpd hpq small pad hk
  intro s w ss ww hP PQ
  let X := (2:ℝ)^k*k
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num) (n := k)
  have X1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le hk2 hk'
  have powX : (2:ℝ)^k ≤ X := le_mul_of_one_le_right (by positivity) hk'
  have sk : (s:ℝ) ≤ k := by exact_mod_cast (show s ≤ k by have := small s ss; omega)
  have e : (extent A W k s:ℝ) ≤ 2*(2:ℝ)^k := by exact_mod_cast (pad s ss).2.2.2.2
  have hv := volume_le hk' ww e
  have poly : (C:ℝ)*((k:ℝ)+s+w+1)^d ≤ D*X := by
    dsimp only [D]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg C)
    calc
      _ ≤ ((R+3)*k)^d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (R+3)^d*(k:ℝ)^d := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpd.trans powX) (by positivity)
  have raw : (extent A W k s:ℝ)*(4*((w:ℝ)+1)+4)+1 ≤ (8*(R+2)+1)*X := by
    have a := mul_le_mul e (show 4*((w:ℝ)+1)+4 ≤ (4*(R+2))*k by linarith)
      (show 0 ≤ 4*((w:ℝ)+1)+4 by positivity) (show 0 ≤ 2*(2:ℝ)^k by positivity)
    dsimp only [X] at X1 ⊢
    linarith only [a,X1]
  have recursive : 2*c*sweepVolume A W k s w+((s:ℝ)+1)*P w ≤ (4*c*(R+1)+2*Q)*X := by
    have v := mul_le_mul_of_nonneg_left hv (show 0 ≤ 2*c by positivity)
    have setup := mul_le_mul (show (s:ℝ)+1 ≤ 2*k by linarith)
      (PQ.trans (mul_le_mul_of_nonneg_left hpq hQ)) hP (show 0 ≤ (2:ℝ)*k by positivity)
    dsimp only [X]
    linarith only [v,setup]
  have G : (sweepArena A W c P k s w:ℝ) ≤ M*X := by
    rw [sweepArena, Nat.cast_max]
    apply max_le
    · push_cast
      have h : 8*(R+2)+1 ≤ M := le_add_of_nonneg_right (by positivity)
      simpa only [extent, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        raw.trans (mul_le_mul_of_nonneg_right h (zero_le_one.trans X1))
    · have pos : 0 ≤ sweepVolume A W k s w := by unfold sweepVolume; positivity
      apply (Nat.floor_le (by positivity)).trans
      have h : 4*c*(R+1)+2*Q ≤ M := le_add_of_nonneg_left (by positivity)
      exact recursive.trans (mul_le_mul_of_nonneg_right h (zero_le_one.trans X1))
  unfold sweepSpace
  push_cast
  dsimp only [X] at poly G X1
  linarith only [poly,G,X1]

private theorem digit_clock {A calls s : ℕ} {ρ D M P G : ℝ} (hA : 1 < A) (hρ : 0 < ρ)
    (hm : 0 ≤ M) (hp : 0 ≤ P) (hg : 0 ≤ G) (t : ℕ → ℝ)
    (ht : ∀ j, t j ≤ M*((2:ℝ)*(A:ℝ)^j)^ρ+P*(calls+1:ℝ)^j)
    (digi : (∑ j : Fin (walshPieceDigits A s).length,
      ((walshPieceDigits A s).get j:ℝ)*((2:ℝ)*(A:ℝ)^(j:ℕ))^ρ) ≤ D*(s:ℝ)^ρ) :
    (∑ j : Fin (walshPieceDigits A s).length,
      ((walshPieceDigits A s).get j:ℝ)*(t j+G)) ≤ (M+G)*(D*(s:ℝ)^ρ)+P*(s:ℝ)^(calls+1) := by
  let m (j : Fin (walshPieceDigits A s).length) : ℝ := (walshPieceDigits A s).get j
  let wt (j : ℕ) := ((2:ℝ)*(A:ℝ)^j)^ρ
  have a1 : (1:ℝ) ≤ A := by exact_mod_cast hA.le
  have wt1 (j) : 1 ≤ wt j := Real.one_le_rpow (by nlinarith [one_le_pow₀ a1 (n := j)]) hρ.le
  calc
    _ ≤ ∑ j, m j*((M+G)*wt j+P*(calls+1:ℝ)^(j:ℕ)) := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have g := le_mul_of_one_le_right hg (wt1 j)
      have h : t j ≤ M*wt j +P*(calls+1:ℝ)^(j:ℕ) := ht j
      linarith only [h,g]
    _ = (M+G)*(∑ j, m j*wt j)+P*(∑ j, m j*(calls+1:ℝ)^(j:ℕ)) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left digi (by positivity))
      (mul_le_mul_of_nonneg_left (walsh_piece_setup_bound hA calls s) hp)

/-- Time and space of the compiled sweep, uniform in the active field and the
record width. The linear scans between two recursive pieces are included for
each repetition in the emitted digit list. -/
theorem eventually_sweepRate {A W calls C d q : ℕ} {ρ B c H R Q g : ℝ} {L P : ℕ → ℝ}
    (hA : 1 < A) (hW : 0 < W) (hρ : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c)
    (hH : 0 ≤ H) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hg : 0 < g) :
    ∃ T S : ℝ, 0 ≤ T ∧ 0 ≤ S ∧ ∀ᶠ k : ℕ in atTop, ∀ s w : ℕ,
      (s:ℝ) ≤ g*k/Real.log (2+k) → (w:ℝ) ≤ R*k → 0 ≤ L w → L w ≤ H*(1+Real.log (2+k)) →
      0 ≤ P w → P w ≤ Q*(k:ℝ)^q →
      (sweepTime A W calls ρ B c L P C d k s w:ℝ) ≤ T*(2:ℝ)^k*k*(1+(k:ℝ))^ρ*(1+Real.log (2+k)) ∧
      (sweepSpace A W c P C d k s w:ℝ) ≤ S*(2:ℝ)^k*k := by
  obtain ⟨S,hS,arena⟩ := eventually_sweepSpaceRate (C := C) (d := d) (q := q) (P := P) hA hW hc hR hQ hg
  obtain ⟨D,hD,digits⟩ := walsh_piece_cost_bound hA hρ
  let E := B*H*(2*(R+1))
  refine ⟨2*S+(E+S)*D+Q,S,by dsimp [E] <;> positivity,hS,?_⟩
  filter_upwards [arena,eventually_poly (q+(calls+1)),WalshPadding.eventually_paddedRows_bound hA hW g hg,
    WalshPadding.eventually_twice_selected_le g hg,eventually_ge_atTop 1] with k room poly pad small hk
  intro s w ss ww hL LH hP PQ
  let X := (2:ℝ)^k*k
  let F := (1+(k:ℝ))^ρ
  let Z := 1+Real.log (2+(k:ℝ))
  let G := sweepSpace A W c P C d k s w
  let V := sweepVolume A W k s w
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have X0 : 0 ≤ X := by dsimp [X] <;> positivity
  have F1 : 1 ≤ F := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hρ.le
  have Z1 : 1 ≤ Z := by dsimp only [Z] <;> linarith [Real.log_nonneg (by linarith : 1 ≤ (2+(k:ℝ)))]
  have sk : (s:ℝ) ≤ k := by exact_mod_cast (show s ≤ k by have := small s ss; omega)
  have sf : (s:ℝ)^ρ ≤ F := Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
  have e : (extent A W k s:ℝ) ≤ 2*(2:ℝ)^k := by exact_mod_cast (pad s ss).2.2.2.2
  have v0 : 0 ≤ V := by dsimp [V,sweepVolume] <;> positivity
  have v : V ≤ (2*(R+1))*X := volume_le hk' ww e
  have hG : (G:ℝ)+1 ≤ S*X := by simpa only [mul_assoc,X,G] using room s w ss ww hP PQ
  refine ⟨?_,by change (G:ℝ) ≤ S*(2:ℝ)^k*k; rw [mul_assoc]; exact (le_add_of_nonneg_right zero_le_one).trans hG⟩
  have localC (j : ℕ) : (stageClock A W calls ρ B L P k s w j:ℝ) ≤
      B*L w*V*((2:ℝ)*(A:ℝ)^j)^ρ + P w*(calls+1:ℝ)^j := Nat.floor_le (by positivity)
  have exactSum := digit_clock hA hρ (M := B*L w*V) (P := P w) (G := (G:ℝ)+1)
    (by positivity) hP (by positivity) _ localC (digits s)
  have LV : B*L w*V ≤ E*(X*Z) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left LH hB) v v0 (show 0 ≤ B*(H*(1+Real.log (2+k))) by
      change 0 ≤ B*(H*Z)
      exact mul_nonneg hB (mul_nonneg hH (zero_le_one.trans Z1)))
    dsimp only [E,Z]
    linarith only [h]
  have XZ : X ≤ X*Z := le_mul_of_one_le_right X0 Z1
  have param := add_le_add LV (hG.trans (mul_le_mul_of_nonneg_left XZ hS))
  have hull : B*L w*V +((G:ℝ)+1) ≤ (E+S)*(X*Z) := by linarith only [param]
  let Y := X*F*Z
  have XleY : X ≤ Y := (le_mul_of_one_le_right X0 F1).trans
    (le_mul_of_one_le_right (mul_nonneg X0 (zero_le_one.trans F1)) Z1)
  have pq : P w*(s:ℝ)^(calls+1) ≤ Q*(2:ℝ)^k := by
    have ss' := pow_le_pow_left₀ (Nat.cast_nonneg s) sk (calls+1)
    have h := mul_le_mul PQ ss' (by positivity) (show 0 ≤ Q*(k:ℝ)^q by positivity)
    exact h.trans (by rw [mul_assoc,←pow_add]; exact mul_le_mul_of_nonneg_left poly hQ)
  have setup := pq.trans (mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (show 0 ≤ (2:ℝ)^k by positivity) hk').trans XleY) hQ)
  have inner := mul_le_mul hull (mul_le_mul_of_nonneg_left sf hD) (by positivity)
    (show 0 ≤ (E+S)*(X*Z) by dsimp [E] <;> positivity)
  have castTime : (sweepTime A W calls ρ B c L P C d k s w:ℝ) = 2*((G:ℝ)+1) +
      ∑ j : Fin (walshPieceDigits A s).length, ((walshPieceDigits A s).get j:ℝ)*
        ((stageClock A W calls ρ B L P k s w j:ℝ)+((G:ℝ)+1)) := by
    simp only [sweepTime,G,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,add_assoc]
  rw [castTime]
  have lead := mul_le_mul_of_nonneg_left (hG.trans (mul_le_mul_of_nonneg_left XleY hS)) (show (0:ℝ)≤2 by norm_num)
  change _ ≤ (2*S+(E+S)*D+Q)*(2:ℝ)^k*k*F*Z
  dsimp only [Y,X] at exactSum setup inner lead ⊢
  linarith only [exactSum,setup,inner,lead]

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseSweep
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Physical time and space for the complete sweep of even Walsh pieces

The record-width and selector bounds hold at each invocation. The machine
constant covers every exceptional finite width, and charges the final copy to
the physical output tape as part of the same asymptotic cost.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass Filter

theorem space_le_clock {ρ : ℝ} (hr : 0 ≤ ρ) (k : ℕ) : sparseSpace k ≤ sparseTime ρ k := by
  have base : 1 ≤ (1+(k:ℝ))^ρ := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α:=ℝ) k]) hr
  have log : 0 ≤ Real.log (2+(k:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  let V := (2:ℝ)^k*k
  have pos : 0 ≤ V := by dsimp [V] <;> positivity
  have raw : V ≤ V*(1+(k:ℝ))^ρ*(1+Real.log (2+(k:ℝ))) :=
    (le_mul_of_one_le_right pos base).trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have bound := raw.trans (Nat.le_ceil _)
  unfold sparseSpace sparseTime
  dsimp only [V] at bound
  exact_mod_cast bound

/-- The exact sweep counters fit the sparse rates on every width. The
constants include all finite exceptional input shapes and are independent
of the program realizing the measured stages. -/
theorem sparseClock_bounds {A W calls C d : ℕ} (ha : 1 < A) (hw : 0 < W)
    {ρ B c : ℝ} {L P : ℕ → ℝ} (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hP : ∀ w, 0 ≤ P w)
    {I : Type} (b : I → Root) {g R H Q : ℝ} {q : ℕ} (hg : 0 < g) (hR : 0 ≤ R) (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (sparse : ∀ i, ((b i).s:ℝ) ≤ g*(b i).k/Real.log (2+(b i).k))
    (width : ∀ i, ((b i).w:ℝ) ≤ R*((b i).k+1))
    (overhead : ∀ i, 0 ≤ L (b i).w ∧ L (b i).w ≤ H*(1+Real.log (2+(b i).k)))
    (setup : ∀ i, P (b i).w ≤ Q*((b i).k+1:ℝ)^q) :
    ∃ M N : ℕ,
      (∀ i, sweepTime A W calls ρ B c L P C d (b i).k (b i).s (b i).w+1 ≤ M*(sparseTime ρ (b i).k+1)) ∧
      (∀ i, sweepSpace A W c P C d (b i).k (b i).s (b i).w+1 ≤ N*(sparseSpace (b i).k+1)) := by
  have rate := eventually_sweepRate (calls:=calls) (C:=C) (d:=d) (q:=q) (L:=L) (P:=P) ha hw hr hB hc hH
    (R:=2*R) (by positivity) (Q:=Q*2^q) (by positivity) hg
  obtain ⟨T,S,_,_,large⟩ := rate
  have major : ∀ᶠ k : ℕ in atTop, ∀ i, (b i).k=k →
      (sweepTime A W calls ρ B c L P C d k (b i).s (b i).w : ℝ) ≤
        T*((2:ℝ)^k*k*(1+(k:ℝ))^ρ*(1+Real.log (2+k))) ∧
      (sweepSpace A W c P C d k (b i).s (b i).w : ℝ) ≤ S*((2:ℝ)^k*k) := by
    filter_upwards [large,eventually_ge_atTop 1] with k bound hk
    intro i eq
    have big : (1:ℝ) ≤ k := by exact_mod_cast hk
    have w := width i
    have s := sparse i
    have o := overhead i
    have q' := setup i
    rw [eq] at w s o q'
    have upper : ((b i).w:ℝ) ≤ (2*R)*k := w.trans (by nlinarith [mul_nonneg hR (sub_nonneg.mpr big)])
    have poly : Q*((k:ℝ)+1)^q ≤ (Q*2^q)*(k:ℝ)^q := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) q) hQ
    obtain ⟨tm,sp⟩ := bound (b i).s (b i).w s upper o.1 o.2 (hP _) (q'.trans poly)
    exact ⟨by simpa [mul_assoc] using tm, by simpa [mul_assoc] using sp⟩
  have nonneg (k : ℕ) : 0 ≤ (2:ℝ)^k*k*(1+(k:ℝ))^ρ*(1+Real.log (2+k)) := by
    have := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) k] : (1:ℝ) ≤ 2+k)
    positivity
  obtain ⟨M,tm⟩ := absorb_small_widths b (sweepTime A W calls ρ B c L P C d) _ nonneg hg.le hR sparse width
    (major.mono (fun _ h i eq => (h i eq).1))
  obtain ⟨N,sp⟩ := absorb_small_widths b (sweepSpace A W c P C d) (fun k => (2:ℝ)^k*k) (fun _ => by positivity)
    hg.le hR sparse width (major.mono (fun _ h i eq => (h i eq).2))
  refine ⟨M,N,tm,fun i => ?_⟩
  simpa only [←Nat.cast_ofNat (R:=ℝ) (n:=2), ←Nat.cast_pow, ←Nat.cast_mul, Nat.ceil_natCast, sparseSpace] using sp i

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedRate
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse runtime of the grouped selected-Walsh pass

The input carries only the compact counters and its original ordered array.
The time bound covers padding, all rounded even pieces, truncation, and the
final parity-dependent butterfly. The tape bound includes the output copy.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space FixedPoint KernelPass PhysicalWalshNode Filter

theorem odd_volume_le (k : ℕ) : Odd.volume k ≤ 2*(sparseSpace k+1) := by
  cases k with
  | zero => decide
  | succ n =>
    have h : n+1+1 ≤ 2*(n+1) := by omega
    have bound := Nat.mul_le_mul_left (2^(n+1)) h
    unfold Odd.volume sparseSpace
    calc
      _ ≤ 2^(n+1)*(2*(n+1)) := bound
      _ ≤ _ := by ring_nf; omega

/-- The per-record ceiling binary logarithm is covered by the logarithmic
scan factor in the sparse time bound, including the singleton input. -/
theorem odd_time_le {ρ : ℝ} (hr : 0 ≤ ρ) : ∃ D : ℕ, ∀ k, Odd.time k ≤ D*(sparseTime ρ k+1) := by
  let d := 1 + (Real.log 2)⁻¹
  have hd : 0 ≤ d := by dsimp [d] <;> positivity
  let D := ⌈2*(d+1)⌉₊+1
  have coef : 2*(d+1) ≤ (D:ℝ) := (Nat.le_ceil _).trans (by dsimp [D]; push_cast <;> linarith)
  refine ⟨D,fun k => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · have pos : 0 < D*(sparseTime ρ 0+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    change 1 ≤ _
    exact pos
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let Z := 1+Real.log (2+(k:ℝ))
  have hz : 1 ≤ Z := by dsimp [Z] <;> linarith [Real.log_nonneg (show 1 ≤ 2+(k:ℝ) by linarith)]
  have l1 : (Nat.clog 2 (k+1):ℝ) ≤ d*logScale (k+1) := by
    exact (show (Nat.clog 2 (k+1):ℝ) ≤ (max 1 (Nat.clog 2 (k+1)):ℕ) by exact_mod_cast le_max_right ..).trans
      (clog_le_logScale (Nat.succ_pos _))
  have l2 : logScale (k+1) ≤ Z := by
    unfold logScale Z
    apply add_le_add_right
    apply Real.log_le_log (by positivity)
    push_cast <;> linarith
  have lg : (Nat.clog 2 (k+1):ℝ)+1 ≤ (d+1)*Z := by
    linarith only [l1,mul_le_mul_of_nonneg_left l2 hd,hz]
  have width : 1 ≤ (1+(k:ℝ))^ρ := Real.one_le_rpow (by linarith) hr
  let V := (2:ℝ)^k*k
  have vn : 0 ≤ V := by dsimp [V] <;> positivity
  have v : V ≤ V*(1+(k:ℝ))^ρ := le_mul_of_one_le_right vn width
  have cost : (Odd.time k:ℝ) ≤ 2*(d+1)*(V*Z) := by
    have base := mul_le_mul (show (k:ℝ)+1 ≤ 2*k by linarith) lg
      (show 0 ≤ (Nat.clog 2 (k+1):ℝ)+1 by positivity) (show 0 ≤ (2:ℝ)*k by positivity)
    have mult := mul_le_mul_of_nonneg_left base (show 0 ≤ (2:ℝ)^k by positivity)
    unfold Odd.time GridTask.recordCost
    push_cast
    dsimp only [V]
    linarith only [mult]
  have raw : V*Z ≤ (sparseTime ρ k:ℝ) :=
    (mul_le_mul_of_nonneg_right v (zero_le_one.trans hz)).trans (Nat.le_ceil _)
  have nat : Odd.time k ≤ D*sparseTime ρ k := by
    exact_mod_cast cost.trans (mul_le_mul coef raw (mul_nonneg vn (zero_le_one.trans hz)) (Nat.cast_nonneg D))
  exact nat.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PrecisionWalshMaskBudget
attribute [-instance] _root_.OAI.Computability.IntegerMultiplication.Adic.power_inst _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sparse width of a synchronized physical Walsh mask

At most one bit per block occurs in an emitted Walsh row. Each block uses at
least four axes except for the merged remainder in the partition, so the
number of designated bits already satisfies the recursive pass's sparsity
budget with constant one.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace BoxFin

/-- Every subset of the designated block bits satisfies the sparsity bound
for the uniform grouped traversal. -/
theorem selected_sparse {k : ℕ} (hb : BoxShape.Valid k (BoxScale.width k) (CoprimeBox.box k))
    (hk : 2 ≤ k) (a : Finset (Fin ((CoprimeBox.box k).length/4))) :
    ((a.image (selectedPosition hb)).card : ℝ) ≤ 1*k / Real.log (2+k) := by
  have count : (a.image (selectedPosition hb)).card ≤ k / BoxScale.width k := by
    have hc := Finset.card_le_univ a
    rw [Fintype.card_fin] at hc
    have hb' := hb.axisCount
    have nonneg := Nat.zero_le (k / BoxScale.width k)
    have hq : (CoprimeBox.box k).length/4 ≤ k / BoxScale.width k := by omega
    exact Finset.card_image_le.trans (hc.trans hq)
  have prod : (a.image (selectedPosition hb)).card * BoxScale.width k ≤ k :=
    (Nat.mul_le_mul_right _ count).trans (Nat.div_mul_le_self ..)
  have w : Real.log (2+k) ≤ (BoxScale.width k : ℝ) := by
    have hc : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by decide) (by omega)
    have p : (k:ℝ) ≤ (2:ℝ)^(Nat.clog 2 k) := by exact_mod_cast Nat.le_pow_clog (by decide : 1<2) k
    have hl : (2:ℝ)+k ≤ 2^(Nat.clog 2 k+1) := by
      rw [pow_succ]
      have h : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)+k) hl
    rw [Real.log_pow] at hlog
    have hs : (Nat.clog 2 k:ℝ)+1 ≤ (BoxScale.width k:ℝ) := by exact_mod_cast (show Nat.clog 2 k+1 ≤ BoxScale.width k by unfold BoxScale.width; omega)
    calc
      _ ≤ ((Nat.clog 2 k+1:ℕ):ℝ)*Real.log 2 := hlog
      _ ≤ ((Nat.clog 2 k+1:ℕ):ℝ)*1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (by positivity)
      _ ≤ _ := by simpa using hs
  apply (le_div_iff₀ (Real.log_pos (show 1 < (2:ℝ)+k by linarith [Nat.cast_nonneg (α:=ℝ) k]))).2
  exact (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans (by simpa using (show ((a.image (selectedPosition hb)).card : ℝ) * (BoxScale.width k : ℝ) ≤ k by exact_mod_cast prod))

end BoxFin

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshAgendaCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.ElementarySweep.address_zero _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.xorIndex_diag _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.Header.dispatch_wire
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective emitted source for the complete recursive Walsh-piece sweep

The same source emitter attaches a template-specific agenda generator before
the tail-recursive, record-preserving loop over the generated descriptors.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode CommonRegisters GeneratorSyntax

/-- Run the effective agenda program with the certified individual step on
the actual trajectory and its integral sum of level-dependent clock charges. -/
theorem generatedSweepNamed {I : Type} {A W : ℕ} {step : Cmd} (hA : 1 < A) (hW : 0 < W)
    (k s w : I → ℕ) (v : I → ℕ → List Dusk.Pair) (t : I → ℕ → ℕ) (space : I → ℕ) :
    let L i := schedule A W hW (k i) (s i) (w i)
    (∀ i j, j ≤ (L i).length → size (v i j) ≤ space i) →
    EffectiveBoundedTask.Runs step (fun z : (i : I) × Fin (L i).length => t z.1 ((L z.1).get z.2).level)
        (fun z => space z.1) (fun z => send (Header.wire A ((L z.1).get z.2),v z.1 z.2))
        (fun z => send (Header.wire A ((L z.1).get z.2),v z.1 (z.2.val+1))) →
    ∃ d C : ℕ,
      let G i := C*(k i+s i+w i+1)^d+space i
      let clock i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits A (s i)).length,
        (walshPieceDigits A (s i)).get j * (t i j+G i+1)
      EffectiveBoundedTask.Runs (sweepCmd A W step) clock G (fun i => send (((tally (k i),tally (s i)),tally (w i+1)),v i 0))
        (fun i => send (v i (L i).length)) := by
  intro L fit piece
  obtain ⟨R,d,_,_,_,headers⟩ := effectiveHeaders.choose_spec
  have hh := headers A W hA hW
  obtain ⟨J,hJ⟩ := hh.task.endpointSize
  let C := 2*(J+1)
  refine ⟨d,C,?_⟩
  have big (p : ℕ×ℕ×ℕ) : (p.1+p.2.1+p.2.2+1)^d ≤ C*(p.1+p.2.1+p.2.2+1)^d :=
    Nat.le_mul_of_pos_left _ (by dsimp [C]; omega)
  apply generatedSweepWith (header:=effectiveHeaders.choose (A,W)) (step:=step) d C hA hW
    (hh.mono big big) _ k s w v t space fit piece
  intro p
  let f := (p.1+p.2.1+p.2.2+1)^d
  have hz : 0 < f := Nat.pow_pos (Nat.succ_pos _)
  apply ((le_max_right _ _).trans (hJ p)).trans
  change J*(f+1) ≤ C*f
  calc
    J*(f+1) ≤ (J+1)*(2*f) := Nat.mul_le_mul (Nat.le_succ _) (by omega)
    _ = C*f := by unfold C; ring

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedFixed
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Fixed commands on the boundary of the grouped Walsh sweep

The six record operations use one command each across all widths, arities
and input arrays. The proofs instantiate each operation on its full input
type before specializing the resource bound to a caller.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint
open EffectiveBoundedTask (Runs)

private theorem easyRuns {α β I : Type} [Codec α] [Codec β] {f : α → β} (hf : Easy f) (xs : I → α) :
    EffectiveBoundedTask.Runs (easyCmd hf) (fun i => size (xs i)) (fun i => size (xs i)+size (xs i))
      (fun i => send (xs i)) (fun i => send (f (xs i))) :=
  (EffectiveBoundedTask.Runs.on (BoundedTask.of_time hf).choose_spec xs)

theorem beginRuns {I : Type} (xs : I → Header × Row) :
    EffectiveBoundedTask.Runs beginCmd (fun i => size (xs i)) (fun i => size (xs i)+size (xs i))
      (fun i => send (xs i)) (fun i => send (Pieces.beginPass (xs i))) :=
  easyRuns Pieces.easy_begin xs

theorem enterRuns {I : Type} (xs : I → Header × (Tally × Row)) :
    EffectiveBoundedTask.Runs enterCmd (fun i => size (xs i)) (fun i => size (xs i)+size (xs i))
      (fun i => send (xs i)) (fun i => send (Pieces.enter (xs i))) :=
  easyRuns Pieces.easy_enter xs

theorem leaveRuns {I : Type} (xs : I → Header × Row) :
    EffectiveBoundedTask.Runs leaveCmd (fun i => size (xs i)) (fun i => size (xs i)+size (xs i))
      (fun i => send (xs i)) (fun i => send (Pieces.leavePass (xs i))) :=
  easyRuns Pieces.easy_leave xs

theorem trimRuns {I : Type} (w n : I → ℕ) (ys : (i : I) → List (Dusk.Grain (w i)))
    (fits : ∀ i, n i ≤ (ys i).length) :
    let V i := ((ys i).length+1)*(w i+1)
    EffectiveBoundedTask.Runs trimCmd V V (fun i => send (tally (n i),(ys i).map Dusk.mark))
      (fun i => send (((ys i).take (n i)).map Dusk.mark)) :=
  EffectiveBoundedTask.Runs.on (Padding.truncate TrimInput.w TrimInput.n TrimInput.ys TrimInput.fits).choose_spec
    (fun i => ⟨w i,n i,ys i,fits i⟩)

theorem makeWidthRuns {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i) (x : (i : I) → ℕ → Record (k i)) :
    EffectiveBoundedTask.Runs makeWidthCmd (Odd.volume ∘ k) (Odd.volume ∘ k)
      (fun i => send ((tally (k i),tally (s i)),Pieces.words (2^k i) (x i)))
      (fun i => send (((tally (k i),tally (s i)),tally (componentBits (k i)+1)),Pieces.words (2^k i) (x i))) :=
  EffectiveBoundedTask.Runs.on (Pieces.makeWidth GridInput.k GridInput.s GridInput.sel GridInput.row).choose_spec
    (fun i => ⟨k i,s i,sel i,x i⟩)

theorem oddRuns {I : Type} (k s : I → ℕ) (sel : ∀ i, s i ≤ k i) (x : (i : I) → ℕ → Record (k i)) :
    EffectiveBoundedTask.Runs oddCmd (Odd.time ∘ k) (Odd.volume ∘ k)
      (fun i => send ((tally (k i),tally (s i)),(List.range (2^k i)).map (Dusk.mark ∘ x i)))
      (fun i => send (Odd.words (Odd.finish (s i) (fun j => x i j.val)))) :=
  EffectiveBoundedTask.Runs.on (Odd.bounded_range GridInput.k GridInput.s GridInput.sel GridInput.row).choose_spec
    (fun i => ⟨k i,s i,sel i,x i⟩)

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPaddingCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.KernelSelectorAlign.columnCodec _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # A named effective padding command

The shared interpreter reads the radix and fanout alongside the two
width counters. Specialization emits those two constants before entering
the interpreter. Every template uses the same finite register set.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.PaddingCommand

open IntegerMultiplication Code Space Staff Strip Carry CommonRegisters GeneratorSyntax EffectiveBoundedTask
open PaddingHeader (extra)

private theorem charge (d C A W : ℕ) : ∃ L, ∀ v : Input, v.A=A → v.W=W → budget d C v + 1 ≤ L*(volume v+1) := by
  obtain ⟨B,hB⟩ := polynomial_le_multiple_array_length d
  let M := C*(A+W+2)^d*B
  refine ⟨M+2*(A+W)+30,fun v hA hW => ?_⟩
  let N := num v.toDescriptor
  have nv : N ≤ volume v := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have positive : 0 < N := Nat.two_pow_pos v.k
  have kbound : v.k < N := Nat.lt_two_pow_self
  have sBound := v.sel
  have marksBound : size (marks v) ≤ 9*volume v := by
    change size (v.xs.map Dusk.mark) ≤ _
    rw [Padding.marks_size,v.len]
    have positive := Nat.two_pow_pos v.k
    dsimp only [volume,num]
    ring_nf
    omega
  have cost : C*(scale v.toDescriptor+1)^d ≤ M*volume v := by
    have hd : scale v.toDescriptor+1 ≤ (A+W+2)*(v.k+1) := by
      dsimp only [scale]; rw [hA,hW,Nat.mul_add,Nat.mul_one,Nat.add_mul]; omega
    calc
      C*(scale v.toDescriptor+1)^d ≤ C*((A+W+2)*(v.k+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
      _ = C*(A+W+2)^d*(v.k+1)^d := by rw [mul_pow,Nat.mul_assoc]
      _ ≤ C*(A+W+2)^d*(B*N) := Nat.mul_le_mul_left _ (hB v.k)
      _ ≤ M*volume v := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ nv
  have inBound : size (params v.toDescriptor,start v) ≤ 2*(A+W)+15*volume v+8 := by
    simp only [params,start,widths,size_prod,size_tally,tally_length,hA,hW]
    omega
  change C*(scale v.toDescriptor+1)^d+size (params v.toDescriptor,start v)+volume v+1 ≤ _
  rw [Nat.add_mul, Nat.add_mul, Nat.mul_add M, Nat.mul_add (2*(A+W))]
  omega

/-- The retained length and all padding records share the original record arena. -/
theorem runs {I : Type} (A W : ℕ) (hA : 1<A) (k s w : I → ℕ) (xs : (i : I) → List (Dusk.Grain (w i)))
    (len : ∀ i, (xs i).length = 2^k i) (sel : ∀ i, s i ≤ k i)
    (occ : ∀ i, extra A W (k i) (s i) ≤ 2^k i) :
    let V i := 2^k i*(w i+1)
    EffectiveBoundedTask.Runs (padCmd A W) V V (fun i => send ((tally (k i),tally (s i)),(xs i).map Dusk.mark))
      (fun i => send (tally (2^k i),Padding.padded (extra A W (k i) (s i)) (xs i))) := by
  intro V
  obtain ⟨d,C,h⟩ := core_exists.choose_spec
  let arg (i : I) : Input := ⟨⟨A,W,k i,s i,hA⟩,w i,xs i,len i,sel i,occ i⟩
  have entered := ParamLiterals.runs A W (core := core) (u := fun i => send (start (arg i))) (h.on arg)
    (fun i => by
      change size (start (arg i)) ≤ budget d C (arg i)
      unfold budget
      conv_rhs => rw [size_prod]
      dsimp only [Prod.fst, Prod.snd]
      omega)
  obtain ⟨L,b⟩ := charge d C A W
  exact entered.bound L L (fun i => b (arg i) rfl rfl) (fun i => b (arg i) rfl rfl)

end PhysicalWalsh.PaddingCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshGroupedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.Benes.generateTables_length _root_.OAI.Computability.NearSquareRoot.Benes.switchLayer_length _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.FixedPoint.coefficientWords_length _root_.OAI.Computability.NearSquareRoot.FixedPoint.extendTable_length _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshBase.flat_records _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.payload_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.row_length _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.word_length _root_.OAI.Computability.NearSquareRoot.RegisterLookup.sweepBody_within _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective grouped selected-Walsh command

A single emitter attaches the grid width, pads the spectator rows, runs the supplied
even-piece command, restores the original length, and dispatches the terminal
parity branch. The varying parameters enter the padding interpreter as literals.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GroupedCommand

open IntegerMultiplication Code Space FixedPoint KernelPass CommonRegisters GeneratorSyntax
open EffectiveBoundedTask KernelEffectiveFamily Filter Pieces

private theorem joinRun {I : Type} {u v w : I → Tree} {t r t' r' : I → ℕ} {c d : Cmd}
    (f : EffectiveBoundedTask.Runs c t r u v) (g : EffectiveBoundedTask.Runs d t' r' v w) :
    EffectiveBoundedTask.Runs (c.join d) (fun i => t i+t' i) (fun i => max (r i) (r' i)) u w :=
  (
      Exists.intro (Classical.choose f + Classical.choose g + 2)
        fun (i : I) (env : Env) (r_1 : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r_1 j).length ≤ base) =>
        let maxSpace := max (r i) (r' i);
        have s1 :=
          have u_1 := Nat.mul_le_mul_left (Classical.choose f) (Nat.succ_le_succ (le_max_left (r i) (r' i)));
          id
            (fun (u_2 : Classical.choose f * (r i + 1) ≤ Classical.choose f * (maxSpace + 1)) =>
              Eq.mpr
                (id
                  (congrArg (LE.le (Classical.choose f * (r i + 1) + 1))
                    (Eq.trans (Nat.add_mul (Classical.choose f + Classical.choose g) 2 (maxSpace + 1))
                      (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) (Classical.choose g) (maxSpace + 1)))
                        (Nat.two_mul (maxSpace + 1))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose f * (r i + 1) ≤ Classical.choose f * (maxSpace + 1) → Classical.choose f * (r i + 1) + 1 ≤ Classical.choose f * (maxSpace + 1) + Classical.choose g * (maxSpace + 1) + (maxSpace + 1 + (maxSpace + 1)))
                  u_2))
            u_1;
        have s2 :=
          have u_1 := Nat.mul_le_mul_left (Classical.choose g) (Nat.succ_le_succ (le_max_right (r i) (r' i)));
          id
            (fun (u_2 : Classical.choose g * (r' i + 1) ≤ Classical.choose g * (maxSpace + 1)) =>
              Eq.mpr
                (id
                  (congrArg (LE.le (Classical.choose g * (r' i + 1)))
                    (Eq.trans (Nat.add_mul (Classical.choose f + Classical.choose g) 2 (maxSpace + 1))
                      (congrFun' (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) (Classical.choose g) (maxSpace + 1)))
                        (2 * (maxSpace + 1))))))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose g * (r' i + 1) ≤ Classical.choose g * (maxSpace + 1) → Classical.choose g * (r' i + 1) ≤ Classical.choose f * (maxSpace + 1) + Classical.choose g * (maxSpace + 1) + 2 * (maxSpace + 1))
                  u_2))
            u_1;
        have first :=
          BoundedFits.mono (Classical.choose_spec f i env r_1 base hr) le_rfl (Nat.add_le_add_left (Nat.le_of_lt s1) base)
            le_rfl;
        have second := BoundedFits.mono (Classical.choose_spec g i env r_1 base hr) le_rfl (Nat.add_le_add_left s2 base) s2;
        BoundedFits.mono (BoundedFits.join first second s1)
          (Eq.mpr
            (id
              (congr
                (congrArg LE.le
                  (congrFun'
                    (congrArg HAdd.hAdd
                      (congr
                        (congrArg HAdd.hAdd
                          (Eq.trans (Nat.mul_add (Classical.choose f) (t i) 1)
                            (congrArg (HAdd.hAdd (Classical.choose f * t i)) (Nat.mul_one (Classical.choose f)))))
                        (Eq.trans (Nat.mul_add (Classical.choose g) (t' i) 1)
                          (congrArg (HAdd.hAdd (Classical.choose g * t' i)) (Nat.mul_one (Classical.choose g))))))
                    2))
                (Eq.trans (Nat.mul_add (Classical.choose f + Classical.choose g + 2) (t i + t' i) 1)
                  (congr
                    (congrArg HAdd.hAdd
                      (Eq.trans (Nat.mul_add (Classical.choose f + Classical.choose g + 2) (t i) (t' i))
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.add_mul (Classical.choose f + Classical.choose g) 2 (t i))
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) (Classical.choose g) (t i)))
                                (Nat.two_mul (t i)))))
                          (Eq.trans (Nat.add_mul (Classical.choose f + Classical.choose g) 2 (t' i))
                            (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) (Classical.choose g) (t' i)))
                              (Nat.two_mul (t' i)))))))
                    (Nat.mul_one (Classical.choose f + Classical.choose g + 2))))))
            ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose f * t i + Classical.choose f + (Classical.choose g * t' i + Classical.choose g) + 2 ≤ Classical.choose f * t i + Classical.choose g * t i + (t i + t i) + (Classical.choose f * t' i + Classical.choose g * t' i + (t' i + t' i)) + (Classical.choose f + Classical.choose g + 2))))
          le_rfl le_rfl)

private theorem parkRun {I : Type} {u v : I → Tree} {t r : I → ℕ} {c : Cmd}
    (f : EffectiveBoundedTask.Runs c t r u v) (z : I → Tree) :
    EffectiveBoundedTask.Runs (rightCmd c) (fun i => (z i).count+t i) (fun i => r i+(z i).count)
      (fun i => .fork (z i) (u i)) (fun i => .fork (z i) (v i)) :=
  (
      Exists.intro (Classical.choose f + 100)
        fun (i : I) (env : Env) (r_1 : Deck) (base : ℕ) (hr : ∀ (j : ℕ), (letters r_1 j).length ≤ base) =>
        let z_1 := z i;
        let subcap := base + z_1.count + Classical.choose f * (r i + 1);
        let depth := (Classical.choose f + 100) * (r i + z_1.count + 1);
        let cap := base + depth;
        have sub :=
          Classical.choose_spec f i env (pile 1 z_1 r_1) (base + z_1.count)
            (DeckCap.pile
              (have this := hr;
              this)
              1 z_1);
        id
          (fun
              (sub :
                BoundedFits env c (pile 0 (u i) (pile 1 z_1 r_1)) (pile 0 (v i) (pile 1 z_1 r_1))
                  (Classical.choose f * (t i + 1)) subcap (Classical.choose f * (r i + 1))) =>
            have run := (Exists.choose_spec sub).right;
            have initial := BoundedRun.start run;
            have finalCap := BoundedRun.finish run;
            have inputCap := initial;
            have outputCap := finalCap;
            have movedCap :=
              DeckCap.pile
                (DeckCap.unpile
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (u i) r_1 1 z_1 ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    inputCap))
                0 z_1;
            have backCap :=
              DeckCap.pile
                (DeckCap.unpile
                  (Eq.mp
                    (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                      (pile_comm 0 (v i) r_1 1 z_1 ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                    outputCap))
                0 z_1;
            have room :=
              id
                (Eq.mpr
                  (id
                    (congr
                      (congrArg LE.le
                        (congrFun'
                          (congrArg HAdd.hAdd
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrFun'
                                  (congrArg HAdd.hAdd
                                    (congrArg (HAdd.hAdd (base + z_1.count))
                                      (Eq.trans (Nat.mul_add (Classical.choose f) (r i) 1)
                                        (congrArg (HAdd.hAdd (Classical.choose f * r i))
                                          (Nat.mul_one (Classical.choose f))))))
                                  z_1.count))
                              (42 * z_1.count)))
                          1))
                      (congrArg (HAdd.hAdd base)
                        (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i + z_1.count) 1)
                          (congr
                            (congrArg HAdd.hAdd
                              (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i) z_1.count)
                                (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) 100 (r i)))
                                  (Nat.add_mul (Classical.choose f) 100 z_1.count))))
                            (Nat.mul_one (Classical.choose f + 100)))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : base + z_1.count + (Classical.choose f * r i + Classical.choose f) + z_1.count + 42 * z_1.count + 1 ≤ base + (Classical.choose f * r i + 100 * r i + (Classical.choose f * z_1.count + 100 * z_1.count) + (Classical.choose f + 100)))));
            have hrmove :=
              id
                (Eq.mpr
                  (id
                    (congrArg (LE.le (42 * z_1.count + 1))
                      (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i + z_1.count) 1)
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i) z_1.count)
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) 100 (r i)))
                                (Nat.add_mul (Classical.choose f) 100 z_1.count))))
                          (Nat.mul_one (Classical.choose f + 100))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * z_1.count + 1 ≤ Classical.choose f * r i + 100 * r i + (Classical.choose f * z_1.count + 100 * z_1.count) + (Classical.choose f + 100))));
            have hrsub :=
              id
                (Eq.mpr
                  (id
                    (congr
                      (congrArg LE.le
                        (congrFun'
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose f) (r i) 1)
                              (congrArg (HAdd.hAdd (Classical.choose f * r i)) (Nat.mul_one (Classical.choose f)))))
                          1))
                      (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i + z_1.count) 1)
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose f + 100) (r i) z_1.count)
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) 100 (r i)))
                                (Nat.add_mul (Classical.choose f) 100 z_1.count))))
                          (Nat.mul_one (Classical.choose f + 100))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose f * r i + Classical.choose f + 1 ≤ Classical.choose f * r i + 100 * r i + (Classical.choose f * z_1.count + 100 * z_1.count) + (Classical.choose f + 100))));
            have out :=
              BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 1)) z_1 env (pile 0 (u i) r_1)
                movedCap
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z_1.count + 42 * z_1.count + 1 ≤ cap → subcap + z_1.count + 42 * z_1.count ≤ cap) room)
                le_rfl;
            have back :=
              BoundedFits.move ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 2)) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 2 ≠ 0)) z_1 env (pile 0 (v i) r_1)
                (Eq.mp
                  (congrArg (fun (_a : Deck) => DeckCap subcap _a)
                    (pile_comm 0 (v i) r_1 1 z_1 ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 0 ≠ 1))))
                  outputCap)
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z_1.count + 42 * z_1.count + 1 ≤ cap → Classical.choose f * (r i + 1) + 1 ≤ depth → subcap + 42 * z_1.count ≤ cap)
                  room hrsub)
                le_rfl;
            have last :=
              BoundedFits.pack z_1 (v i) r_1 0 env
                (DeckCap.mono (DeckCap.coverFork backCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z_1.count + 42 * z_1.count + 1 ≤ cap → Classical.choose f * (r i + 1) + 1 ≤ depth → subcap + z_1.count + 1 ≤ cap)
                    room hrsub));
            have first :=
              BoundedFits.mono sub le_rfl
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z_1.count + 42 * z_1.count + 1 ≤ cap → Classical.choose f * (r i + 1) + 1 ≤ depth → subcap ≤ cap)
                  room hrsub)
                le_rfl;
            have joined :=
              BoundedFits.join
                (Eq.mp
                  (congrArg
                    (fun (_a : Deck) =>
                      BoundedFits env (move 0 1 2) (pile 0 z_1 (pile 0 (u i) r_1)) _a (42 * z_1.count) cap (42 * z_1.count))
                    (pile_comm 1 z_1 r_1 0 (u i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                  out)
                (BoundedFits.join first
                  (BoundedFits.join
                    (Eq.mp
                      (congrArg
                        (fun (_a : Deck) =>
                          BoundedFits env (move 1 0 2) _a (pile 0 z_1 (pile 0 (v i) r_1)) (42 * z_1.count) cap
                            (42 * z_1.count))
                        (pile_comm 1 z_1 r_1 0 (v i) ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 1 ≠ 0))))
                      back)
                    last hrmove)
                  hrsub)
                hrmove;
            have all :=
              BoundedFits.pair joined
                (DeckCap.mono (DeckCap.coverFork movedCap)
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : subcap + z_1.count + 42 * z_1.count + 1 ≤ cap → Classical.choose f * (r i + 1) + 1 ≤ depth → subcap + z_1.count + 1 ≤ cap)
                    room hrsub))
                ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : Classical.choose f * (r i + 1) + 1 ≤ depth → 1 ≤ depth) hrsub);
            BoundedFits.mono all
              (id
                (Eq.mpr
                  (id
                    (congr
                      (congrArg LE.le
                        (congrFun'
                          (congrArg HAdd.hAdd
                            (congrFun'
                              (congrArg HAdd.hAdd
                                (congrArg (HAdd.hAdd (42 * (z i).count))
                                  (congrFun'
                                    (congrArg HAdd.hAdd
                                      (congrFun'
                                        (congrArg HAdd.hAdd
                                          (Eq.trans (Nat.mul_add (Classical.choose f) (t i) 1)
                                            (congrArg (HAdd.hAdd (Classical.choose f * t i))
                                              (Nat.mul_one (Classical.choose f)))))
                                        (42 * (z i).count + 1 + 2)))
                                    2)))
                              2))
                          4))
                      (Eq.trans (Nat.mul_add (Classical.choose f + 100) ((z i).count + t i) 1)
                        (congr
                          (congrArg HAdd.hAdd
                            (Eq.trans (Nat.mul_add (Classical.choose f + 100) (z i).count (t i))
                              (congr (congrArg HAdd.hAdd (Nat.add_mul (Classical.choose f) 100 (z i).count))
                                (Nat.add_mul (Classical.choose f) 100 (t i)))))
                          (Nat.mul_one (Classical.choose f + 100))))))
                  ((by intros; (first | omega | decide | (simp_all; done) | (simp_all; omega)) : 42 * (z i).count + (Classical.choose f * t i + Classical.choose f + (42 * (z i).count + 1 + 2) + 2) + 2 + 4 ≤ Classical.choose f * (z i).count + 100 * (z i).count + (Classical.choose f * t i + 100 * t i) + (Classical.choose f + 100)))))
              le_rfl le_rfl)
          sub)

private theorem conformRun {I : Type} {u v u' v' : I → Tree} {t r t' r' : I → ℕ} {c : Cmd}
    (f : EffectiveBoundedTask.Runs c t r u v) (ht : ∀ i,t i=t' i) (hr : ∀ i,r i=r' i)
    (hu : ∀ i,u i=u' i) (hv : ∀ i,v i=v' i) : EffectiveBoundedTask.Runs c t' r' u' v' :=
  (funext ht) ▸ (funext hr) ▸ (funext hu) ▸ (funext hv) ▸ f

variable {I : Type}
theorem boundaries (A W : ℕ) (hA : 1<A) (hw : 0<W) (cSweep : Cmd) (k s w : I → ℕ) (x y : (i : I) → ℕ → Dusk.Grain (w i))
    (sel : ∀ i,s i≤k i) (occ : ∀ i,PaddingHeader.extra A W (k i) (s i) ≤ 2^k i)
    (t r : I → ℕ) :
    let h i := ((tally (k i),tally (s i)),tally (w i+1))
    let n i := 2^k i
    let m i := extent A W (k i) (s i)
    let V i := n i*(w i+1)
    EffectiveBoundedTask.Runs cSweep t r (fun i => send (h i,words (m i) (zeroAfter (n i) (x i))))
      (fun i => send (words (m i) (y i))) →
    EffectiveBoundedTask.Runs (boundaryCmd (PaddingCommand.padCmd A W) cSweep) (fun i => V i+t i) (fun i => V i+r i) (fun i => send (h i,words (n i) (x i)))
      (fun i => send ((tally (k i),tally (s i)),words (n i) (y i))) := by
  intro h n m V sweep
  let e i := PaddingHeader.extra A W (k i) (s i)
  have mEq (i : I) : n i + e i = m i := Padding.total A hw (sel i)
  let init i := (h i,words (n i) (x i))
  let full i := (h i,(tally (n i),words (m i) (zeroAfter (n i) (x i))))
  let tail i := (((h i).1,tally (n i)),words (m i) (y i))
  let f i := (List.range (n i)).map (x i)
  have pad₀ := PaddingCommand.runs A W hA k s w f (by intro i; simp [f,n]) sel occ
  have pad : EffectiveBoundedTask.Runs (PaddingCommand.padCmd A W) V V (fun i => send ((h i).1,words (n i) (x i)))
      (fun i => send (tally (n i),words (m i) (zeroAfter (n i) (x i)))) := by
    apply conformRun pad₀ (fun _ => rfl) (fun _ => rfl) _ _
    · intro i; simp only [f,words,List.map_map,h,n]
    · intro i; rw [← mEq i,padded_words]
  have trim₀ := trimRuns w n (fun i => (List.range (m i)).map (y i)) (by
    intro i; simp only [List.length_map,List.length_range]; have := mEq i; omega)
  have trim : EffectiveBoundedTask.Runs trimCmd (fun i => (m i+1)*(w i+1)) (fun i => (m i+1)*(w i+1))
      (fun i => send (tally (n i),words (m i) (y i))) (fun i => send (words (n i) (y i))) := by
    apply conformRun trim₀ _ _ _ _
    · intro i; simp only [List.length_map,List.length_range]
    · intro i; simp only [List.length_map,List.length_range]
    · intro i; simp only [words,List.map_map]
    · intro i; rw [take_words (show n i ≤ m i by have := mEq i; omega)]
  have a := beginRuns init
  have c := enterRuns full
  have e' := leaveRuns tail
  have chain := joinRun (joinRun (joinRun (joinRun (joinRun a (parkRun pad (fun i => send (h i)))) c)
    (parkRun sweep (fun i => send ((h i).1,tally (n i))))) e') (parkRun trim (fun i => send (h i).1))
  exact chain.bound 200 200
    (fun i => (boundaryBudget A W hw k s w x y sel occ t r i).1)
    (fun i => (boundaryBudget A W hw k s w x y sel occ t r i).2)

/-- Time and peak occupancy of the named command on an indexed family of roots. -/
theorem groupedPass {a W : ℕ} (hw : 0<W) (p : Plan (a+1) W W) (ha : 1 < a+1) (cSweep : Cmd)
    (k s : I → ℕ) (x : (i : I) → ℕ → Record (k i)) (sel : ∀ i,s i ≤ k i)
    (occ : ∀ i,PaddingHeader.extra (a+1) W (k i) (s i) ≤ 2^k i)
    (t r : I → ℕ) :
    let b i := root (k i) (s i) (x i)
    EffectiveBoundedTask.Runs cSweep t r (fun i => send (((tally (k i),tally (s i)),tally (componentBits (k i)+1)),
        words ((b i).size (a:=a) (W:=W)) (b i).row))
      (fun i => send ((b i).stream hw p ((b i).pieces (a:=a) hw).length)) →
    EffectiveBoundedTask.Runs (command (a+1) W cSweep) (fun i => t i+Odd.time (k i)) (fun i => r i+Odd.volume (k i))
      (fun i => send ((tally (k i),tally (s i)),words (2^k i) (x i)))
      (fun i => send (Odd.words (result hw p (k i) (s i) (x i)))) := by
  intro b sweep
  let y i := (b i).stage hw p ((b i).pieces (a:=a) hw).length
  have centered := GroupedCommand.boundaries (a+1) W ha hw cSweep k s (fun i => componentBits (k i)) x y sel occ t r sweep
  have whole := joinRun (joinRun (makeWidthRuns k s sel x) centered) (oddRuns k s sel y)
  apply whole.bound 110 110 <;> intro i
  all_goals
    have ratio : 2^k i*(componentBits (k i)+1) ≤ 96*Odd.volume (k i) := by
      unfold Odd.volume componentBits; ring_nf; omega
    have vt : Odd.volume (k i) ≤ Odd.time (k i) := Nat.mul_le_mul_left _ (GridTask.width_le_recordCost _)
  · change Odd.volume (k i)+(2^k i*(componentBits (k i)+1)+t i)+Odd.time (k i)+1 ≤ _
    omega
  · change max (max (Odd.volume (k i)) (2^k i*(componentBits (k i)+1)+r i)) (Odd.volume (k i))+1 ≤ _
    omega

/-- Sparse time and linear space survive all finite-grid boundary operations. -/
theorem sparse {a W : ℕ} (hw : 0<W) (p : Plan (a+1) W W) (ha : 1 < a+1) (cSweep : Cmd)
    (k s : I → ℕ) (x : (i : I) → ℕ → Record (k i)) (sel : ∀ i,s i ≤ k i)
    (occ : ∀ i,PaddingHeader.extra (a+1) W (k i) (s i) ≤ 2^k i)
    {ρ : ℝ} (hr : 0 ≤ ρ) :
    let b i := root (k i) (s i) (x i)
    EffectiveBoundedTask.Runs cSweep (sparseTime ρ ∘ k) (sparseSpace ∘ k)
      (fun i => send (((tally (k i),tally (s i)),tally (componentBits (k i)+1)),
        words ((b i).size (a:=a) (W:=W)) (b i).row))
      (fun i => send ((b i).stream hw p ((b i).pieces (a:=a) hw).length)) →
    EffectiveBoundedTask.Runs (command (a+1) W cSweep) (sparseTime ρ ∘ k) (sparseSpace ∘ k)
      (fun i => send ((tally (k i),tally (s i)),words (2^k i) (x i)))
      (fun i => send (Odd.words (result hw p (k i) (s i) (x i)))) := by
  intro b h
  have run := GroupedCommand.groupedPass hw p ha cSweep k s x sel occ _ _ h
  obtain ⟨D,ht⟩ := odd_time_le hr
  exact run.bound (D+1) 3
    (fun i => by dsimp only [Function.comp_apply]; rw [Nat.succ_mul]; have := ht (k i); omega)
    (fun i => by dsimp only [Function.comp_apply]; have := odd_volume_le (k i); omega)

end PhysicalWalsh.GroupedCommand

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseCutoff
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Explicit cutoff for sparse spectator padding

A lower bound on the logarithm makes the total selected width small enough
to reserve one spectator bit for every fanout bit at every recursion level.
The bound works for every template radix.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.SparseCutoff

theorem log_bound {G W k : ℕ} (hk : threshold G W ≤ k) :
    (W+1:ℝ)*(G+1) ≤ Real.log (2+k) := by
  let n := (W+1)*(G+1)
  have hnum : (2:ℝ)^(2*n) ≤ (k:ℝ) := by exact_mod_cast hk
  have logle := Real.log_le_log (by positivity : 0 < (2:ℝ)^(2*n))
    (hnum.trans (by linarith : (k:ℝ) ≤ 2+k))
  rw [Real.log_pow] at logle
  have log2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have factor := mul_le_mul_of_nonneg_left log2 (by positivity : 0 ≤ (2:ℝ)*(n:ℝ))
  have H : (n:ℝ) ≤ Real.log (2+k) := by push_cast at logle <;> linarith
  exact_mod_cast H

theorem selected_bound {G W k s : ℕ} (hk : threshold G W ≤ k)
    {g : ℝ} (hg : 0 < g) (cap : g ≤ G+1)
    (hs : (s:ℝ) ≤ g*k/Real.log (2+k)) : (W+1)*s ≤ k := by
  have lower : (W+1:ℝ)*g ≤ Real.log (2+k) :=
    (mul_le_mul_of_nonneg_left cap (by positivity)).trans (log_bound hk)
  have hlog : 0 < Real.log (2+(k:ℝ)) := (mul_pos (by positivity) hg).trans_le lower
  have e := (mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg s)).trans ((le_div_iff₀ hlog).mp hs)
  have H : ((W+1:ℝ)*s)*g ≤ (k:ℝ)*g := by linarith only [e]
  exact_mod_cast (le_of_mul_le_mul_right H hg)

theorem fanout {G W k s : ℕ} (A : ℕ) (hk : threshold G W ≤ k) {g : ℝ} (hg : 0 < g)
    (cap : g ≤ G+1) (hs : (s:ℝ) ≤ g*k/Real.log (2+k)) :
    W^WalshPadding.depth A s ≤ 2^(k-s) := by
  have bound := selected_bound hk hg cap hs
  rw [Nat.succ_mul] at bound
  have hd : WalshPadding.depth A s ≤ s := (Nat.log_le_self _ _).trans (Nat.div_le_self ..)
  calc
    W^WalshPadding.depth A s ≤ (2^W)^WalshPadding.depth A s :=
      Nat.pow_le_pow_left W.lt_two_pow_self.le _
    _ = 2^(W*WalshPadding.depth A s) := (pow_mul ..).symm
    _ ≤ 2^(k-s) := Nat.pow_le_pow_right (by decide) (by have h := Nat.mul_le_mul_left W hd; omega)

theorem geometry {G W k s : ℕ} (A : ℕ) (hW : 0 < W) (hk : threshold G W ≤ k)
    {g : ℝ} (hg : 0 < g) (cap : g ≤ G+1) (hs : (s:ℝ) ≤ g*k/Real.log (2+k)) :
    s ≤ k ∧ PaddingHeader.extra A W k s ≤ 2^k := by
  have width := selected_bound hk hg cap hs
  rw [Nat.succ_mul] at width
  have small : s ≤ k := by omega
  have doubled := WalshPadding.paddedRows_le_double hW (fanout A hk hg cap hs)
  refine ⟨small,?_⟩
  calc
    PaddingHeader.extra A W k s ≤ 2^(k-s)*2^s := Nat.mul_le_mul_right _ (by
      omega)
    _ = 2^k := by rw [← pow_add, Nat.sub_add_cancel small]

end PhysicalWalsh.SparseCutoff

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSelectedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.Generator.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.Generator.SerializeRows.rank_header _root_.OAI.Computability.NearSquareRoot.Generator.Staged.entry_eq _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.blank_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.letter_ltr _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.axisRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_colors _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_source _root_.OAI.Computability.NearSquareRoot.InterchangeROMAddress.slotRows_target _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_query _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.InterchangeROMRepair.Physical.LocalTable.Lift.render_cat _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_fork _root_.OAI.Computability.NearSquareRoot.InterchangeROMTable.spelling_nil _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.XorWindow.cell_at _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterTable.symbol_ltr _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_entry _root_.OAI.Computability.NearSquareRoot.StagingControl.digit_finished _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_bit _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_blank _root_.OAI.Computability.NearSquareRoot.StagingLetters.embed_sep _root_.OAI.Computability.NearSquareRoot.StagingOpen.begin_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.end_one _root_.OAI.Computability.NearSquareRoot.StagingOpen.pause _root_.OAI.Computability.NearSquareRoot.StagingSerialize.at_zero _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_neg _root_.OAI.Computability.NearSquareRoot.StagingSerialize.content_nil _root_.OAI.Computability.NearSquareRoot.StagingSerialize.header_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_blank _root_.OAI.Computability.NearSquareRoot.StagingSerialize.read_put _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Effective command for Walsh on any Boolean selection mask

Only the grouped transform and the positional router appear as source parameters.
The mask scan, cursor rearrangements and their controller arithmetic have fixed
command files across all plans, record widths, and selected sets.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code KernelPass FixedPoint EffectiveBoundedTask CommonRegisters
  KernelEffectiveFamily GeneratorSyntax Filter Space Controlled.Reflections

noncomputable section

/-- `conjugate` for the command that it builds. -/
theorem conjugate_run {I : Type} {fwd grp rev : Cmd} (k s : I → ℕ) (hs : ∀ i,s i ≤ k i) (p : (i : I) → Equiv.Perm (Fin (k i)))
    (x u v y : (i : I) → Fin (2^k i) → Record (k i)) (t r tg rg : I → ℕ)
    (forward : EffectiveBoundedTask.Runs fwd t r (fun i => send (table (p i),Odd.words (x i))) (fun i => send (Odd.words (u i))))
    (grouped : EffectiveBoundedTask.Runs grp tg rg (fun i => send ((tally (k i),tally (s i)),Odd.words (u i)))
      (fun i => send (Odd.words (v i))))
    (reverse : EffectiveBoundedTask.Runs rev t r (fun i => send (table (p i).symm,Odd.words (v i))) (fun i => send (Odd.words (y i)))) :
    EffectiveBoundedTask.Runs
      (((((beginCmd.join (leftCmd fwd)).join middleCmd).join (leftCmd grp)).join restoreCmd).join rev)
      (fun i => t i+tg i+Odd.volume (k i)) (fun i => max (r i) (rg i)+Odd.volume (k i))
      (fun i => send (control (s i) (p i), Odd.words (x i))) (fun i => send (Odd.words (y i))) := by
  let h i := control (s i) (p i)
  let a i := (h i,Odd.words (x i))
  let b i := (Odd.words (u i),((h i).1,(h i).2.2))
  let c i := (Odd.words (v i),(h i).2.2)
  obtain ⟨B,hB⟩ := beginCmd_run
  obtain ⟨M,hM⟩ := middleCmd_run
  obtain ⟨E,hE⟩ := restoreCmd_run
  have beginRun := Runs.of_time (c := beginCmd) (t := fun i => size (a i)) (u := fun i => send (a i))
    (v := fun i => send (((a i).1.2.1,(a i).2),((a i).1.1,(a i).1.2.2))) ⟨B,fun i => hB (a i)⟩
  have middleRun := Runs.of_time (c := middleCmd) (t := fun i => size (b i)) (u := fun i => send (b i))
    (v := fun i => send (((b i).2.1,(b i).1),(b i).2.2)) ⟨M,fun i => hM (b i)⟩
  have endRun := Runs.of_time (c := restoreCmd) (t := fun i => size (c i)) (u := fun i => send (c i))
    (v := fun i => send ((c i).2,(c i).1)) ⟨E,fun i => hE (c i)⟩
  have chain := Runs.explicit_compose (Runs.explicit_compose (Runs.explicit_compose
    (Runs.explicit_compose (Runs.explicit_compose beginRun
      (Runs.explicit_left forward (fun i => send ((h i).1,(h i).2.2)))) middleRun)
    (Runs.explicit_left grouped (fun i => send (h i).2.2))) endRun) reverse
  apply Runs.explicit_bound chain 1300 1000 <;> intro i
  all_goals
    have kv : k i+1 ≤ Odd.volume (k i) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have small : size (h i).1 ≤ 4*Odd.volume (k i)+3 := by
      have := hs i; simp only [h,control,size_prod,size_tally,tally_length]; omega
    have f := table_volume (p i)
    have g : size (h i).2.2 ≤ 2*Odd.volume (k i) := table_volume (p i).symm
    have aSize : size (a i) ≤ 410*Odd.volume (k i)+8 := by
      change (size (h i).1+(size (table (p i))+size (h i).2.2+1)+1)+size (Odd.words (x i))+1 ≤ _
      have := row_volume (x i); omega
    have parked : size ((h i).1,(h i).2.2) ≤ 6*Odd.volume (k i)+4 := by
      change size (h i).1+size (h i).2.2+1 ≤ _; omega
    have bSize : size (b i) ≤ 410*Odd.volume (k i)+6 := by
      change size (Odd.words (u i))+size ((h i).1,(h i).2.2)+1 ≤ _; have := row_volume (u i); omega
    have cSize : size (c i) ≤ 405*Odd.volume (k i)+3 := by
      change size (Odd.words (v i))+size (h i).2.2+1 ≤ _; have := row_volume (v i); omega
  · change size (a i)+t i+size (b i)+tg i+size (c i)+t i+1 ≤ _
    omega
  · change max (max (max (max (max (size (a i)+size (a i)) (r i+size ((h i).1,(h i).2.2)))
      (size (b i)+size (b i))) (rg i+size (h i).2.2)) (size (c i)+size (c i))) (r i)+1 ≤ _
    omega

private theorem selectedFromTables_run {I : Type} {ρ : ℝ} {K : ℕ} {router grouped : Cmd} (hr : 0 ≤ ρ)
    (route : PositionRunsAt router ρ K)
    (k s : I → ℕ) (large : ∀ i,K≤k i) (sel : ∀ i,s i≤k i) (g : (i : I) → Equiv.Perm (Fin (k i)))
    (x y : (i : I) → Fin (2^k i) → Record (k i))
    (inner : EffectiveBoundedTask.Runs grouped (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send ((tally (k i),tally (s i)),Odd.words (x i ∘ (BoxFin.bitAddress (g i)).symm)))
      (fun i => send (Odd.words (y i)))) :
    EffectiveBoundedTask.Runs
      (((((beginCmd.join (leftCmd router)).join middleCmd).join (leftCmd grouped)).join restoreCmd).join router)
      (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send (control (s i) (g i),Odd.words (x i))) (fun i => send (Odd.words (y i ∘ BoxFin.bitAddress (g i)))) := by
  let f (i : I) : {v : PositionInput // K ≤ v.k} := ⟨⟨k i,g i,x i⟩,large i⟩
  let u (i : I) : {v : PositionInput // K ≤ v.k} := ⟨⟨k i,(g i).symm,y i⟩,large i⟩
  have pre := Runs.on route f
  have post := Runs.on route u
  have run := conjugate_run k s sel g x (fun i => x i ∘ (BoxFin.bitAddress (g i)).symm) y
    (fun i => y i ∘ BoxFin.bitAddress (g i)) _ _ _ _ pre inner post
  apply Runs.explicit_bound run 6 5 <;> intro i
  all_goals
    have v := Pieces.odd_volume_le (k i)
    have t := Pieces.space_le_clock hr (k i)
  · change Pieces.sparseTime ρ (k i)+Pieces.sparseTime ρ (k i)+Odd.volume (k i)+1 ≤ _
    dsimp only [Function.comp_apply]; omega
  · change max (Pieces.sparseSpace (k i)) (Pieces.sparseSpace (k i))+Odd.volume (k i)+1 ≤ _
    dsimp only [Function.comp_apply]; omega

private theorem selectedTask_run {a W K₀ : ℕ} {router groupedC : Cmd} (hw : 0 < W) (p : Plan (a+1) W W)
    {ρ : ℝ} (hr : 0 ≤ ρ) (route : PositionRunsAt router ρ K₀)
    {I : Type} (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (mask : I → List Bool) (x : (i : I) → Fin (2^k i) → Record (k i))
    (large₀ : ∀ i, K₀ ≤ k i) (hm : ∀ i, mask i = flags (bits i))
    (grouped : EffectiveBoundedTask.Runs groupedC (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send ((tally (k i),tally (bits i).card),Pieces.words (2^k i) (lift (gatherInput (gatherPerm (bits i)) (x i)))))
      (fun i => send (Odd.words (Pieces.result hw p (k i) (bits i).card (lift (gatherInput (gatherPerm (bits i)) (x i))))))) :
    EffectiveBoundedTask.Runs (selectedCmd router groupedC) (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send (mask i,Odd.words (x i))) (fun i => send (Odd.words (selectedResult hw p (bits i) (x i)))) := by
  let s i := (bits i).card
  let pos i := gatherPerm (bits i)
  let v i := lift (gatherInput (pos i) (x i))
  let y i := Pieces.result hw p (k i) (s i) (v i)
  have canonical : EffectiveBoundedTask.Runs groupedC (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send ((tally (k i),tally (s i)),Odd.words (x i ∘ (BoxFin.bitAddress (pos i)).symm)))
      (fun i => send (Odd.words (y i))) := by
    refine Runs.explicit_conform grouped (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun _ => rfl)
    rw [lift_words]; rfl
  have tables := selectedFromTables_run hr route k s large₀ (fun i => by simpa [s] using (bits i).card_le_univ)
    pos x y canonical
  have maskRun : EffectiveBoundedTask.Runs maskCmd (fun m : List Bool => Odd.volume m.length)
      (fun m => Odd.volume m.length) send (fun m => send (control (m.count true) (GatherMask.perm m))) :=
    GatherMask.control_volume.choose_spec
  have generated := Runs.explicit_left (Runs.on maskRun mask) (fun i => send (Odd.words (x i)))
  dsimp only [Function.comp_apply] at generated
  have packet i : control ((mask i).count true) (GatherMask.perm (mask i)) = control (s i) (pos i) := by
    rw [hm i]; exact (control_eq (bits i)).symm
  simp only [packet] at generated
  have chain := Runs.explicit_compose generated tables
  unfold selectedCmd
  apply Runs.explicit_bound chain 1000 1000 <;> intro i
  all_goals
    have len : (mask i).length=k i := by rw [hm i]; simp [flags]
    have volume := Pieces.odd_volume_le (k i)
    have rate := Pieces.space_le_clock hr (k i)
    have row : size (Odd.words (x i)) ≤ 400*Odd.volume (k i)+1 := by
      rw [← lift_words,Pieces.words_size]; unfold Odd.volume componentBits; ring_nf; omega
  · change Odd.volume (mask i).length+Pieces.sparseTime ρ (k i)+1 ≤ _
    rw [len]; dsimp only [Function.comp_apply]; omega
  · change max (Odd.volume (mask i).length+size (Odd.words (x i))) (Pieces.sparseSpace (k i))+1 ≤ _
    rw [len]; dsimp only [Function.comp_apply]; omega

/-- Run the chosen source files on the actual gathered input and return the
rounded result to its original addresses. -/
theorem selectedTaskNamed {a W K₀ : ℕ} (hw : 0 < W) (p : Plan (a+1) W W) (router grouped : Cmd)
    {ρ : ℝ} (hr : 0 ≤ ρ) (route : PositionRunsAt router ρ K₀)
    {I : Type} (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (mask : I → List Bool) (x : (i : I) → Fin (2^k i) → Record (k i))
    (large : ∀ i, K₀ ≤ k i) (hm : ∀ i, mask i = flags (bits i))
    (inner : EffectiveBoundedTask.Runs grouped (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send ((tally (k i),tally (bits i).card),Pieces.words (2^k i) (lift (gatherInput (gatherPerm (bits i)) (x i)))))
      (fun i => send (Odd.words (Pieces.result hw p (k i) (bits i).card (lift (gatherInput (gatherPerm (bits i)) (x i))))))) :
    EffectiveBoundedTask.Runs (selectedCmd router grouped) (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send (mask i,Odd.words (x i))) (fun i => send (Odd.words (selectedResult hw p (bits i) (x i)))) :=
  selectedTask_run hw p hr route k bits mask x large hm inner

end
end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshRoundedCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Named rounded piece sweep on the physical input trajectory -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space KernelPass PhysicalWalshNode

variable {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W)

/-- Use the single effective agenda interpreter and the indicated emitted
piece command. Only the constant factors in its clock and arena are chosen. -/
theorem roundedSweepNamed {I : Type} (step : Cmd) (ha : 1<a+1) (b : I → Root)
    (capacity : ∀ i,(b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1))
    (fits : ∀ i,(b i).Feasible hw p ha) (T S : Shape → ℕ)
    (raw : EffectiveBoundedTask.Runs step (fun v : Admissible hw p => T v.val.shape) (fun v => S v.val.shape)
      (fun v => buffer (a+1) v.val.shape v.val.row)
      (fun v => buffer (a+1) v.val.shape (run hw p v.val.shape v.val.row)))
    (clockAt : I → ℕ → ℕ) (arena : I → ℕ)
    (times : ∀ i (j : Fin ((b i).pieces (a:=a) hw).length), T (((b i).pieces hw).get j) ≤
      clockAt i (((b i).pieces hw).get j).level)
    (spaces : ∀ i (j : Fin ((b i).pieces (a:=a) hw).length), S (((b i).pieces hw).get j) ≤ arena i)
    (vol : ∀ i, (b i).size (a:=a) (W:=W)*(4*((b i).w+1)+4)+1 ≤ arena i) :
    ∃ d C : ℕ,
      let G i := C*((b i).k+(b i).s+(b i).w+1)^d+arena i
      let time i := 2*(G i+1) + ∑ j : Fin (walshPieceDigits (a+1) (b i).s).length,
        (walshPieceDigits (a+1) (b i).s).get j * (clockAt i j+G i+1)
      EffectiveBoundedTask.Runs (sweepCmd (a+1) W step) time G (fun i => send (((tally (b i).k,tally (b i).s),tally ((b i).w+1)),
          words ((b i).size (a:=a) (W:=W)) (b i).row))
        (fun i => send ((b i).stream hw p ((b i).pieces (a:=a) hw).length)) := by
  let L (i : I) := (b i).pieces (a:=a) hw
  let X := (i : I) × Fin (L i).length
  have packet (z : X) := reachedPackets hw p ha (b z.1) (capacity _) (fits _) z.2
  let inv (z : X) := (packet z).choose
  have localRun := (raw.on inv).mono (fun z => ((congrArg T (packet z).choose_spec.1).trans_le (times z.1 z.2)))
    (fun z => ((congrArg S (packet z).choose_spec.1).trans_le (spaces z.1 z.2)))
  apply generatedSweepNamed ha hw (fun i => (b i).k) (fun i => (b i).s) (fun i => (b i).w)
    (fun i => (b i).stream hw p) clockAt arena
  · intro i j _; exact ((b i).stream_size hw p j).le.trans (vol i)
  · obtain ⟨C,run⟩ := localRun
    refine ⟨C,fun z env r base reserve => ?_⟩
    have check := run z env r base reserve
    change BoundedFits _ _ (pile 0 (buffer _ (inv z).val.shape (inv z).val.row) _)
      (pile 0 (buffer _ (inv z).val.shape _) _) _ _ _ at check
    simpa only [(packet z).choose_spec.2.1,(packet z).choose_spec.2.2,inv] using check

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPieceRateCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.PhysicalWalshNode.FrontDispatch.instDecidableFitsReserve _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Closed piece rates for the generated sweep command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

/-- The named sweep runs the supplied piece command on the sequentially
reached records, charging each level with its exact schedule multiplicity. -/
theorem roundedSweepRateNamed {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W) (piece : Cmd)
    {ρ B c : ℝ} {L P : ℕ → ℝ} (hP : ∀ w, 0 ≤ P w)
    (raw : EffectiveBoundedTask.Runs piece
      (fun v : Admitted hw p => pieceTimeBound (a+1) p.calls ρ B L P v.val.shape)
      (fun v => pieceSpaceBound (a+1) c P v.val.shape) (rawInput hw p) (rawOutput hw p))
    {I : Type} (ha : 1 < a+1) (b : I → Root)
    (capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1))
    (fits : ∀ i, (b i).Feasible hw p ha) :
    ∃ d C : ℕ, EffectiveBoundedTask.Runs (sweepCmd (a+1) W piece)
      (fun i => sweepTime (a+1) W p.calls ρ B c L P C d (b i).k (b i).s (b i).w)
      (fun i => sweepSpace (a+1) W c P C d (b i).k (b i).s (b i).w)
      (fun i => input (a:=a) (W:=W) (b i)) (fun i => output hw p (b i)) := by
  apply roundedSweepNamed hw p piece ha b capacity fits
    (pieceTimeBound (a+1) p.calls ρ B L P) (pieceSpaceBound (a+1) c P) raw
    (fun i => stageClock (a+1) W p.calls ρ B L P (b i).k (b i).s (b i).w)
    (fun i => sweepArena (a+1) W c P (b i).k (b i).s (b i).w)
  · exact fun i j => (stageClock_at hw ha (b i) j p.calls ρ B L P).le
  · exact fun i j => sweepArena_at hw ha (b i) j c P hP
  · exact fun _ => le_max_left ..

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshSparseCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Uniform sparse bounds on the generated Walsh sweep command -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.Pieces

open IntegerMultiplication Code PhysicalWalshNode KernelPass

/-- The compact-header agenda interpreter runs the supplied piece command,
including all repeated stages, within the sparse time and space bounds. -/
theorem sparseRoundedSweepNamed {a W : ℕ} (hw : 0 < W) (p : Plan (a+1) W W) (piece : Cmd)
    (ha : 1 < a+1)
    {ρ B c : ℝ} {L P : ℕ → ℝ} (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hP : ∀ w, 0 ≤ P w)
    (raw : EffectiveBoundedTask.Runs piece
      (fun v : Admitted hw p => pieceTimeBound (a+1) p.calls ρ B L P v.val.shape)
      (fun v => pieceSpaceBound (a+1) c P v.val.shape) (rawInput hw p) (rawOutput hw p))
    {I : Type} (b : I → Root)
    (capacity : ∀ i, (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1)) (fits : ∀ i, (b i).Feasible hw p ha)
    {g R H Q : ℝ} {q : ℕ} (hg : 0 < g) (hR : 0 ≤ R) (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (sparse : ∀ i, ((b i).s:ℝ) ≤ g*(b i).k/Real.log (2+(b i).k))
    (width : ∀ i, ((b i).w:ℝ) ≤ R*((b i).k+1))
    (overhead : ∀ i, 0 ≤ L (b i).w ∧ L (b i).w ≤ H*(1+Real.log (2+(b i).k)))
    (setup : ∀ i, P (b i).w ≤ Q*((b i).k+1:ℝ)^q) :
    EffectiveBoundedTask.Runs (sweepCmd (a+1) W piece)
      (fun i => sparseTime ρ (b i).k) (fun i => sparseSpace (b i).k)
      (fun i => input (a:=a) (W:=W) (b i)) (fun i => output hw p (b i)) := by
  obtain ⟨d,C,run⟩ := roundedSweepRateNamed hw p piece hP raw ha b capacity fits
  obtain ⟨M,N,tm,sp⟩ := sparseClock_bounds (calls:=p.calls) (C:=C) (d:=d) ha hw hr hB hc hP b
    hg hR hH hQ sparse width overhead setup
  exact run.bound M N tm sp

end PhysicalWalsh.Pieces

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_PhysicalWalshPlanCommand
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p0 _root_.OAI.Computability.NearSquareRoot.PencilSearch.instEncodableZModOfNatNat_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.addMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.coefficients_length _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverse_zero _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.mulMod_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rem_length _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.CRTTable.row_length _root_.OAI.Computability.NearSquareRoot.CRTTable.subtractMul_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax.packedCandidate_square _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelMix _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_labelTable _root_.OAI.Computability.NearSquareRoot.KernelPass.Plan.calls_wrap _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_addPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_emptyPlan _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_renumber _root_.OAI.Computability.NearSquareRoot.KernelPass.Rect.calls_times _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PencilDyadicMix.rowMix_calls _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.RegisterWitness.rightBody_within _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Emitted selected-Walsh program in original record order

The source file combines the mask scanner, both position permutations, physical
padding, the agenda of even pieces and its odd-bit terminal branch. The two
source parameters are the position router and the recursive piece evaluator.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace PhysicalWalsh.GatherProgram

open IntegerMultiplication Code FixedPoint KernelPass PhysicalWalshNode Matrix
open CommonRegisters GeneratorSyntax

/-- At the explicit threshold, the emitted command attains the sparse clock
and linear live-space bounds and approximates the Walsh matrix on exactly
the bits specified by the physical input mask. -/
theorem planPassAt {a W K₀ M G : ℕ} (hw : 0 < W) (p : Plan (a+1) W W) (ha : 1 < a+1)
    (router piece : Cmd) (correct : Correct p) (factor : recursionFactor p ≤ M)
    {ρ B c : ℝ} {L P : ℕ → ℝ} (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hP : ∀ w,0 ≤ P w)
    (raw : EffectiveBoundedTask.Runs piece
      (fun v : Admitted hw p => pieceTimeBound (a+1) p.calls ρ B L P v.val.shape)
      (fun v => pieceSpaceBound (a+1) c P v.val.shape) (rawInput hw p) (rawOutput hw p))
    (route : PositionRunsAt router ρ K₀)
    {g H Q : ℝ} {q : ℕ} (hg : 0 < g) (cap : g ≤ G+1) (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    {I : Type} (k : I → ℕ) (bits : (i : I) → Finset (Fin (k i)))
    (mask : I → List Bool) (x : (i : I) → Fin (2^k i) → Record (k i))
    (large : ∀ i, selectedCutoff K₀ G W M ≤ k i) (hm : ∀ i, mask i = flags (bits i))
    (sparse : ∀ i, ((bits i).card : ℝ) ≤ g*k i/Real.log (2+k i))
    (norm : ∀ i, ‖recordArray (x i)‖ ≤ (2:ℝ)^(13*k i))
    (overhead : ∀ i, 0 ≤ L (componentBits (k i)) ∧ L (componentBits (k i)) ≤ H*(1+Real.log (2+k i)))
    (setup : ∀ i, P (componentBits (k i)) ≤ Q*(k i+1:ℝ)^q) :
    EffectiveBoundedTask.Runs (planCmd (a+1) W router piece) (Pieces.sparseTime ρ ∘ k) (Pieces.sparseSpace ∘ k)
      (fun i => send (mask i,Odd.words (x i)))
      (fun i => send (Odd.words (selectedResult hw p (bits i) (x i)))) ∧
    ∀ i, ‖recordArray (selectedResult hw p (bits i) (x i)) - WithLp.toLp 2
      (BoxFin.flatWalsh (bits i) *ᵥ (fun j => FixedPoint.value (k i) (x i j)))‖ ≤ 1/(2:ℝ)^(50*k i) := by
  let s i := (bits i).card
  let pos i := gatherPerm (bits i)
  let v i := lift (gatherInput (pos i) (x i))
  let b i := Pieces.root (k i) (s i) (v i)
  have routeLarge i : K₀ ≤ k i := (le_max_left ..).trans (large i)
  have geomLarge i : SparseCutoff.threshold G W ≤ k i := (le_max_left ..).trans ((le_max_right ..).trans (large i))
  have numLarge i : precisionCutoff M ≤ k i := (le_max_right ..).trans ((le_max_right ..).trans (large i))
  have geom i := SparseCutoff.geometry (a+1) hw (geomLarge i) hg cap (sparse i)
  have guards i := accurate_of_cutoff ha hw p correct factor (numLarge i) (bits i) (pos i)
    (gatherPerm_low (bits i)) (x i) (norm i)
  have capacity (i) : (b i).size (a:=a) (W:=W) ≤ 2^((b i).w+1) := by
    change Pieces.extent (a+1) W (k i) (s i) ≤ 2^(componentBits (k i)+1)
    unfold Pieces.extent
    rw [←Padding.total (a+1) hw (geom i).1]
    calc
      _ ≤ 2^k i + 2^k i := Nat.add_le_add_left (geom i).2 _
      _ = 2^(k i+1) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by unfold componentBits; omega)
  have wbound (i) : ((b i).w:ℝ) ≤ 96*((b i).k+1) := by
    change ((96*k i+4:ℕ):ℝ) ≤ 96*((k i:ℝ)+1)
    push_cast <;> linarith
  have even := Pieces.sparseRoundedSweepNamed hw p piece ha hr hB hc hP raw b capacity (fun i => (guards i).1)
    hg (by norm_num : (0:ℝ) ≤ 96) hH hQ sparse wbound overhead setup
  have grouped := GroupedCommand.sparse hw p ha _ k s v (fun i => (geom i).1) (fun i => (geom i).2) hr.le even
  exact ⟨selectedTaskNamed hw p router _ hr.le route k bits mask x routeLarge hm grouped,fun i => (guards i).2⟩

end PhysicalWalsh.GatherProgram

end NearSquareRoot
end Computability
end OAI
end

section
-- module Solutions.OAIQ684N.NearSquareRoot_FixedLayerWalshSource
attribute [-instance] _root_.OAI.Computability.NearSquareRoot.Benes.PackedBatchHeader.PassPoint.finiteAtWidth _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFiniteIdxLtrArea _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.instFinitePtrLtrArea _root_.OAI.Computability.NearSquareRoot.FarRectangles.labelKeyFintype _root_.OAI.Computability.NearSquareRoot.FixedCandidate.CRTKernel.Batch.instNeZeroNatModulusBox _root_.OAI.Computability.NearSquareRoot.Interchange.RepairProgram.width_ne_zero _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p0 _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p1 _root_.OAI.Computability.NearSquareRoot.GeneratorPipeline.instFintypeK'_solutions _root_.OAI.Computability.NearSquareRoot.GeneratorInputRun.instFintypeK'_solutions_p2
attribute [-simp] _root_.OAI.Computability.NearSquareRoot.CRTTable.fieldDecode_length _root_.OAI.Computability.NearSquareRoot.CRTTable.inverseOffset_length _root_.OAI.Computability.NearSquareRoot.CRTTable.leftRuler_length _root_.OAI.Computability.NearSquareRoot.CRTTable.reduceRow_modulus _root_.OAI.Computability.NearSquareRoot.CRTTable.rotation_length _root_.OAI.Computability.NearSquareRoot.ChunkDispatch.tops_output _root_.OAI.Computability.NearSquareRoot.Controlled.decodePort_encoded _root_.OAI.Computability.NearSquareRoot.GeneratorSyntax.Pack.digitEntry_rank _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.eqWord_true _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.modulus_tally _root_.OAI.Computability.NearSquareRoot.InterchangeBeadConvert.get_put _root_.OAI.Computability.NearSquareRoot.InterchangeROMBinary.chooseWidth_tally _root_.OAI.Computability.NearSquareRoot.InterchangeROMColors.Labeled.encode_answer _root_.OAI.Computability.NearSquareRoot.InterchangeROMFrame.internal_header _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.original _root_.OAI.Computability.NearSquareRoot.InterchangeROMLeaf.permuted _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_gather _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_pivot _root_.OAI.Computability.NearSquareRoot.OpcodeProgram.dispatch_width _root_.OAI.Computability.NearSquareRoot.PhysicalWalsh.PositionCloth.untie_mark _root_.OAI.Computability.NearSquareRoot.PhysicalWalshSwapCodec.decode_word _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.PermDirectory.forTicket_header _root_.OAI.Computability.NearSquareRoot.ShortFourier.BatchWord.sourceTable_length _root_.OAI.Computability.NearSquareRoot.ShortFourier.RadixAddressTape.digit_faceWord _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_length _root_.OAI.Computability.NearSquareRoot.StagingSerialize.body_spell _root_.OAI.Computability.NearSquareRoot.StagingSerialize.pairs_term _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.offset_value _root_.OAI.Computability.NearSquareRoot.InterchangeAffineMask.stamp_value _root_.OAI.Computability.NearSquareRoot.Controlled.PermutationLayout.times_length
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Input envelopes and sharp traces for actual Walsh tickets -/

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

variable {P : Type} {I : P → Type}
  (r : P → Raw) {num den : P → ℕ} (sel : ∀ j, Selected (num j) (den j) (r j))
  (router piece : P → Cmd) (n : ∀ j,I j → ℕ) (hv : ∀ j i,Directory (n j i))
  (dir : ∀ j,I j → Bool)

theorem walshInput_norm (j : P) (e : WalshRowInput n hv dir j) :
    ‖recordArray e.val.payload‖ ≤ (2:ℝ)^(13*addressBits (n j e.val.instanceIndex)) := by
  let _ := BoxFin.modulus_neZero (hv j e.val.instanceIndex)
  exact ((ProductRecovery.pull (index (hv j e.val.instanceIndex))).norm_map
    (recordArray e.val.payload)).symm.le.trans e.val.inRange

theorem two_of_walshCut {K k : ℕ} {r : Raw} (h : walshTemplateCut K r ≤ k) : 2 ≤ k := by
  have precision : precisionCutoff (rawFactor r) ≤ k :=
    (le_max_right ..).trans ((le_max_right ..).trans h)
  apply le_trans _ precision
  change 2^1 ≤ 2^(4*(rawFactor r+1))
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- A restriction of the actual ticket domain can use the sharp estimate
without changing any opcode of the selected program. -/
theorem walshSource_sparse_q684_oai {J : Type} (j : P) (row : J → WalshRowInput n hv dir j)
    {ρ B c H Q : ℝ} {L S : ℕ → ℝ} {q K : ℕ}
    (hr : 0 < ρ) (hB : 0 ≤ B) (hc : 0 ≤ c) (hS : ∀ w,0 ≤ S w)
    (hH : 0 ≤ H) (hQ : 0 ≤ Q)
    (raw : let a := (dimensions (r j)).1
      let hw : 0 < (dimensions (r j)).2 := (sel j).wide.trans' (by decide)
      Runs (piece j)
        (fun v : PhysicalWalshNode.Admitted hw (sel j).plan => pieceTimeBound (a+1) (sel j).plan.calls ρ B L S v.val.shape)
        (fun v => pieceSpaceBound (a+1) c S v.val.shape)
        (rawInput hw (sel j).plan) (rawOutput hw (sel j).plan))
    (route : PositionRunsAt (router j) ρ K)
    (large : ∀ i,walshTemplateCut K (r j) ≤ addressBits (n j (row i).val.instanceIndex))
    (overhead : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
      0 ≤ L (componentBits k) ∧ L (componentBits k) ≤ H*(1+Real.log (2+k)))
    (setup : ∀ i,let k := addressBits (n j (row i).val.instanceIndex)
      S (componentBits k) ≤ Q*(k+1:ℝ)^q) :
    Runs (walshSource r router piece j)
      (fun i => Pieces.sparseTime ρ (addressBits (n j (row i).val.instanceIndex)))
      (fun i => Pieces.sparseSpace (addressBits (n j (row i).val.instanceIndex)))
      (fun i => walshRawArgument n hv dir j (row i)) (fun i => walshRawReply r sel n hv dir j (row i)) := by
  let k i := addressBits (n j (row i).val.instanceIndex)
  let bits i := walshBits (hv j (row i).val.instanceIndex) (dir j (row i).val.instanceIndex)
    (row i).val.position.val (row i).val.position.isLt
  have hw := (show 0 < 2 by decide).trans_le (sel j).wide
  have ha := (show 1 < 5 by decide).trans_le (sel j).large
  exact (planPassAt hw (sel j).plan ha (router j) (piece j) (sel j).correct (selectedFactor_q684 (sel j))
    hr hB hc hS raw route (g:=1) (G:=0) (q:=q) (by norm_num) (by norm_num) hH hQ k bits
    (fun i => flags (bits i)) (fun i => (row i).val.payload) large (fun _ => rfl)
    (fun i => BoxFin.selected_sparse (hv j (row i).val.instanceIndex) (two_of_walshCut (large i)) _)
    (fun i => walshInput_norm n hv dir j (row i)) overhead setup).1

end FixedLayer

end

end NearSquareRoot
end Computability
end OAI
end

theorem solution : type_of% @OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684_oai := @OAI.Computability.NearSquareRoot.FixedLayer.walshSource_sparse_q684_oai
