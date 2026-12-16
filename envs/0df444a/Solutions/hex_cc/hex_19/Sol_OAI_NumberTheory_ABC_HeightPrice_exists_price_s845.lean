-- Prove2me | solution 1 for OAI.NumberTheory.ABC.HeightPrice.exists_price_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T07:27:56.641836+00:00
-- url     : https://prove2.me/submissions/5c63210d-43c6-4813-8a03-9da39a6dcf05

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Algebra.Order.Monoid.TypeTags
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_2b.hex_29.Def_OAIQ845VU019
import Theorems.hex_88.hex_a2.Thm_OAI_NumberTheory_ABC_HeightPrice_menu_s845
import Theorems.hex_6b.hex_bf.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Price_Height_archOnly_height_s845
import Theorems.hex_d0.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_TransferLaws_assemblyStep_s845
import Theorems.hex_a3.hex_5b.Thm_OAI_NumberTheory_Transcendence_Schanuel_Cube_of_estimates_s845
import Theorems.hex_6f.hex_0c.Thm_OAI_NumberTheory_Transcendence_Schanuel_TensorPrice_of_estimates_s845
import Theorems.hex_c4.hex_d2.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_apply_s845
import Theorems.hex_82.hex_88.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_const_s845
import Theorems.hex_98.hex_b4.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_eq_s845
import Theorems.hex_ce.hex_ee.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Codec_Easy_prod_s845
import Theorems.hex_10.hex_a9.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CompressionImpliesPhaseA_assemblyStep_s845
import Theorems.hex_af.hex_43.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_CrossingImpliesPatch_assemblyStep_s845
import Theorems.hex_2b.hex_31.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_add_s845
import Theorems.hex_51.hex_fe.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_ite_s845
import Theorems.hex_1d.hex_b2.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Digits_mul_s845
import Theorems.hex_9a.hex_18.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_HasOpenLift_assemblyStep_s845
import Theorems.hex_f9.hex_61.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Host_assemblyStep_s845
import Theorems.hex_bb.hex_05.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_PatchImpliesCompression_assemblyStep_s845
import Theorems.hex_3b.hex_21.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Recut_assemblyStep_s845
import Theorems.hex_2f.hex_50.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_SparseGenus_assemblyStep_s845
import Theorems.hex_72.hex_94.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_Test_imp_s845
import Theorems.hex_7f.hex_12.Thm_OAI_NumberTheory_Transcendence_Tensor_WireGeometry_MetricResults_assemblyStep_s845
import Theorems.hex_65.hex_26.Thm_OAI_NumberTheory_Transcendence_Tensor_WireGeometry_PriceGeometry_assemblyStep_s845

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Arch
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euclidean magnitude at infinity

Basic API, in particular multiplicativity under tensor products.
Compare the corresponding complex Euclidean lemmas in OpenAI's
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Operator`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence Tensor
open NumberField

variable {K X Y I : Type} [Field K]

section

variable (v : InfinitePlace K)

lemma archEu_mk [Fintype X] (σ : K →+* ℂ) (T : X → K) :
    archEu (.mk σ) T = ‖WithLp.toLp 2 (σ ∘ T)‖ := by
  rw [archEu, finsum_eq_sum_of_fintype, EuclideanSpace.norm_eq]
  rfl

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Place_Product
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instFiniteDimensionalRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.instNormedAlgebraRealCompletionInf _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.Above.val_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_equivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.coe_ringEquivReal _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.embedding_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivComplex_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.equivReal_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_embedding _root_.OAI.NumberTheory.Transcendence.Arith.Place.Infinity.norm_equivComplex _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Arith.Place.abv_smul_apply _root_.OAI.NumberTheory.Transcendence.Arith.Place.base_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.coe_mapUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapEquiv_symm _root_.OAI.NumberTheory.Transcendence.Arith.Place.mapUnits_algebraUnits _root_.OAI.NumberTheory.Transcendence.Arith.Place.map_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.norm_map _root_.OAI.NumberTheory.Transcendence.Arith.Place.relDeg_id _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap _root_.OAI.NumberTheory.Transcendence.Arith.RootI.equiv_algebraMap_real _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Sums over places

* `Place.product_formula` in additive form with weights (for absolute heights).
* `Emb.place` and counting embeddings.
* Invariance of weighted sums under extension of the field.
* Identifying weighted sums with the adelic mean.
-/

section
noncomputable section


open NumberField
open scoped Classical BigOperators

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

open Function

namespace Place

lemma sum_weight_comap [DecidableEq (Place K)] (i : K →+* L) (v : Place K) :
    (∑ᶠ w : Place L, if w.comap i = v then w.weight else 0) = v.weight := by
  have hf : HasFiniteSupport (fun u => if u = v then (1 : ℝ) else 0) :=
    (Set.finite_singleton v).subset fun u hu =>
      of_not_not fun h => hu (ite_eq_right (show u ≠ v from h))
  have hh := weighted_comap i hf
  rw [finsum_eq_single (fun v' : Place K => _) v (by intros; simp_all)] at hh
  simpa [mul_ite] using hh

lemma comap_surjective (i : K →+* L) : Surjective (comap i) := by
  intro v
  by_contra! hv
  exact v.weight_pos.ne' (by simpa [hv] using (sum_weight_comap i v).symm)

end Place

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Layout_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Layout operations, locality and product decomposition -/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' S'' X Y Z I K : Type}
variable {A : I → Type}
variable (L : Layout S X) (M : Layout S Y) (N : Layout S Z) (D : ∀ i, Layout S (A i))

/-! ## Supports -/

/-! ## Map identities -/

/-! ## Local maps -/

/-! ## Decomposition into site indices -/

theorem coord_surjective (s : S) : Function.Surjective (L.coord s) :=
  Quotient.mk_surjective

theorem local_legEquiv [Nonempty X] :
    L.Local (pi fun s => atom s (L.Leg s)) L.legEquiv :=
  local_pi (fun s => (L.at_coord s).local_atom)

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Layout_Restrictions
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Restrictions

Pure tensors are closed under local pullback, pointwise multiplication, and
contraction (summing out variables of a product layout). These give a
calculus of restrictions on finite formats.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

variable {S S' X Y Z X' Y' I K K' : Type}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
variable {T T' : X → K} {U : Y → K} {V : Z → K}

section Monoid
variable [CommMonoid K]

theorem Pure.tmul (h : L.Pure T) (k : M.Pure U) :
    (L.prod M).Pure (tmul T U) :=
  (h.pull (L.local_fst M)).mul (k.pull (L.local_snd M))

end Monoid

/-! ## Restriction calculus -/

/-! ## Multiplexing restrictions -/

end OAI.NumberTheory.Transcendence.Tensor.Layout
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Soft
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Soft maximum API

Elementary arithmetic and finite-sum rules, for use with tensor prices.
`soft w c` is the log-sum-exp at width `w`, on the extended half-line
`WithBot ℝ`. For strictly positive width, the transform
`expBot (scaleBot w⁻¹ x)` takes soft maximum to plain sum
(`expBot_soft`).

We use natural logarithms. At width zero the soft maximum agrees with
the ordinary maximum. Most bounds include this endpoint. The width should be nonnegative; some identities are
stated generally where they do hold without this assumption.

Highlights:
* `soft_const`, `soft_le_add_log_card`, `le_soft`: basic bounds.
* `soft_fiberwise`: associativity.
* `sum_soft`, `nsmul_soft`: sums/cartesian products, like
  `Fintype.prod_sum` for ordinary products and sums.
* `continuous_soft`: continuity in the entries at fixed width.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Function

/-! ## Exponential -/

variable {x y : WithBot ℝ}

/-! ## Logarithm -/

variable {a b : ℝ}

/-! ## Scaling -/

attribute [local simp] scaleBot_coe

/-! ## Basic soft maximum identities -/

variable {I J : Type*} [Fintype I] [Fintype J] {w : ℝ}

/-! ## Iterated soft maximum -/

variable {K : I → Type*} [∀ i, Fintype (K i)]

/-! ## Continuity -/

lemma continuous_scaleBot (ha : 0 < a) : Continuous (scaleBot a) := by
  let e : WithBot ℝ ≃o WithBot ℝ :=
    { toFun := scaleBot a
      invFun := scaleBot a⁻¹
      left_inv := by
        intro x
        rw [scaleBot_scaleBot, inv_mul_cancel₀ ha.ne', scaleBot_one]
      right_inv := by
        intro x
        rw [scaleBot_scaleBot, mul_inv_cancel₀ ha.ne', scaleBot_one]
      map_rel_iff' := scaleBot_le_scaleBot ha }
  exact e.continuous

/-- Continuity of the soft maximum in all entries, at fixed nonnegative width. -/
lemma continuous_soft (hw : 0 ≤ w) : Continuous (soft (I := I) w) := by
  rcases hw.eq_or_lt with hz | hp
  · subst w
    unfold soft
    simp only [↓reduceIte]
    exact Continuous.finset_sup_apply fun i _ => continuous_apply i
  unfold soft
  simp only [ite_eq_right hp.ne']
  exact (continuous_scaleBot hp).comp (continuous_logBot.comp (continuous_finsetSum _ fun i _ =>
    continuous_expBot.comp ((continuous_scaleBot (inv_pos.mpr hp)).comp (continuous_apply i))))

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Sampling
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interface lemmas for the product formula
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice

open OAI.NumberTheory.Transcendence Tensor Arith

variable {K A X : Type} [Field K] [NumberField K] [Field A] [Finite X]

/-- Product formula indexed by any finite type of distinct places. -/
lemma ProductFormulaAt.query {H : ColdPrice A} {i : K →+* A}
    (h : H.ProductFormulaAt i) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {I : Type} [Fintype I]
    {v : I → FinPlace K} (hv : Function.Injective v) {t : ℝ} (ht : 0 < t) :
    ∃ P : ∀ j, Sample H i t (v j),
      0 ≤ (∑ j, (v j).place.weight * ((P j).price.real L (i ∘ T) - H.real L (i ∘ T))) +
        t * Price.arch T := by
  classical
  let s := Finset.univ.image v
  obtain ⟨P, hP⟩ := h L hn hi s ht
  let e : I ≃ s := .ofBijective (fun j => ⟨v j, by simp [s]⟩) ⟨
    fun _ _ h => hv (congrArg Subtype.val h),
    by
      rintro ⟨_, hx⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨j, rfl⟩⟩
  rw [← e.sum_comp] at hP
  exact ⟨fun j => P (e j), hP⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Arith_Place_RelativeLemmas
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic facts on places in extensions -/

section
noncomputable section


open NumberField Function Filter Topology
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable {K L M : Type*} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]

namespace Place

variable {i : K →+* L} {j : L →+* M} {v : Place K} {w : Place L} {u : Place M}

instance instNonemptyAbove (i : K →+* L) (v : Place K) : Nonempty (Above i v) := by
  obtain ⟨w, hw⟩ := comap_surjective i v
  exact ⟨w, hw⟩

lemma sum_weight_above (i : K →+* L) (v : Place K) :
    ∑ w : Above i v, w.val.weight = v.weight := by
  rw [← finsum_eq_sum_of_fintype, finsum_subtype_eq_finsum_cond]
  simp only [finsum_eq_if]
  exact sum_weight_comap i v

end Place

namespace FinPlace

open Place

variable (i : K →+* L) (v : FinPlace K)

instance instNonemptyAbove : Nonempty (Above i v) := ⟨(aboveEquiv i v).symm (Classical.arbitrary _)⟩

end FinPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Price.archEu_zero _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

private lemma finite_arch (T : X → K) : Function.HasFiniteSupport (logArch T) :=
  (Set.finite_range Place.inf).subset (by
    rintro (_ | _) h
    · exact ⟨_, rfl⟩
    · exact (h rfl).elim)

private lemma arch_eq (T : X → K) :
    arch T = ∑ᶠ v, v.weight * logArch T v := by
  have hf : Function.HasFiniteSupport (fun v => v.weight * logArch T v) :=
    (finite_arch T).mul_right Place.weight
  rw [Place.finsum_split hf]
  simp [logArch, arch]

/-- The archimedean term in product formula is invariant under field extension. -/
lemma arch_map (i : K →+* F) (T : X → K) : arch (i ∘ T) = arch T := by
  rw [arch_eq, arch_eq, ← Place.weighted_comap i (finite_arch T)]
  exact finsum_congr fun w => by cases w <;> rfl

end Price

namespace ColdPrice

variable [Finite X] {A : Type} [Field A]

private lemma weight_above (i : K →+* F) (v : FinPlace K) :
    ∑ w : FinPlace.Above i v, w.val.place.weight = v.place.weight := by
  rw [← Place.sum_weight_above i v.place, ← (FinPlace.aboveEquiv i v).sum_comp]
  rfl

/-- Product formula test on a subfield, retaining samples above it. -/
theorem ProductFormulaAt.from_subfield {H : ColdPrice A} {j : F →+* A}
    (h : H.ProductFormulaAt j) (i : K →+* F) (L : Layout Plane X) {T : X → K}
    (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x))
    (s : Finset (FinPlace K)) {t : ℝ} (ht : 0 < t) :
    ∃ P : s → (Σ w, Sample H j t w),
      (∀ v : s, ∀ x : K, (P v).2.av (j (i x)) = v.val.abv x ^ t) ∧
      0 ≤ (∑ v : s, v.val.place.weight *
        ((P v).2.price.real L (j ∘ i ∘ T) - H.real L (j ∘ i ∘ T))) + t * Price.arch T := by
  have hinj : Function.Injective
      (fun k : (Σ v : s, FinPlace.Above i v) => k.2.val) := by
    rintro ⟨v, w⟩ ⟨v', w'⟩ (e : w.val = w'.val)
    have ev : v = v' := Subtype.ext (by rw [← w.property, ← w'.property, e])
    subst v'
    cases Subtype.ext e
    rfl
  have hn' : i ∘ T ≠ 0 := by simpa [funext_iff] using hn
  have hi' : ∀ x, IsIntegral ℤ ((i ∘ T) x) := fun x =>
    (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..)
  obtain ⟨P, hP⟩ := h.query L hn' hi' hinj ht
  rw [Price.arch_map, Fintype.sum_sigma] at hP
  choose w hw using fun v : s => Finite.exists_max (fun w =>
    (P ⟨v, w⟩).price.real L (j ∘ i ∘ T))
  refine ⟨fun v => ⟨_, P ⟨v, w v⟩⟩, fun v x => ?_, ?_⟩
  · refine ((P ⟨v, w v⟩).av_map _).trans ?_
    change (w v).val.abv (i x) ^ t = _
    rw [← FinPlace.abv_comap, (w v).property]
  · refine hP.trans (add_le_add (Finset.sum_le_sum fun v _ => ?_) le_rfl)
    rw [← weight_above i v, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
      (sub_le_sub (hw v z) le_rfl) z.val.place.weight_pos.le

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

/-! ## Wires -/

namespace Wires

theorem layout_map (W : Wires S) (f : S → S') :
    (W.map f).layout = W.layout.map f := by
  simp [map,layout,Layout.wire]

theorem cost_map_le [Dist S] [Dist S'] (W : Wires S) (f : S → S') {c : ℝ}
    (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    (W.map f).cost ≤ c * W.cost := by
  simp only [map,cost,Finset.mul_sum, ← mul_assoc]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (hf _ _) (bits_nonneg _)

end Wires

variable [Dist S] {L : Layout S X} {M : Layout S Y}
variable {T T' : X → ℂ} {U : Y → ℂ} {p q r d : ℝ}

/-! ## Exact supply -/

theorem Supply.map [Dist S'] (h : Supply L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    Supply (L.map f) T (c * p) := by
  obtain ⟨W,hw,e⟩ := h
  refine ⟨W.map f, (W.cost_map_le f hf).trans (mul_le_mul_of_nonneg_left hw hc), ?_⟩
  rw [W.layout_map f]
  exact e.map f

/-! ## Short sums -/

namespace ShortSupply

theorem map [Dist S'] (h : ShortSupply L T p r) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    ShortSupply (L.map f) T (c * p) r := by
  obtain ⟨I,inst,W,hI,hw,e⟩ := h
  exact ⟨I,inst,W,hI,fun i => (hw i).map f hc hf,e⟩

end ShortSupply

/-! ## Tensor price upper bounds -/

namespace TP

theorem map [Dist S'] (h : TP L T p) (f : S → S') {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ s t, dist (f s) (f t) ≤ c * dist s t) :
    TP (L.map f) T (c * p) := by
  intro ε hε
  let δ := ε / (c+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : c * δ + δ = ε := by unfold δ; field_simp
  filter_upwards [h δ hδ] with n hn
  replace hn := hn.map f hc hf
  rw [Layout.pow, Layout.map_pi, ← mul_assoc, mul_add] at hn
  exact hn.mono (by gcongr; linarith) (by gcongr; linarith [mul_nonneg hc hδ.le])

end TP

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Tensor
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCoeFunPriceForallObjReal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pull_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.scale_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.zero_apply _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.ρ_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

variable {r s t : Raw K S}

/-! ### Commutative monoid -/

/-! ### Restriction -/

namespace Obj

variable {x y z a b : Obj K S}

/-! ### Supports -/

lemma supp_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x*y).supp = x.supp ∪ y.supp := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  obtain ⟨s,rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, supp_obj (by rw [Raw.prod_obj]; exact mul_ne_zero hx hy),
    supp_obj hx, supp_obj hy]
  apply Set.Subset.antisymm (Layout.supp_prod _ _)
  obtain ⟨i,_⟩ := Raw.exists_ne hx
  obtain ⟨j,_⟩ := Raw.exists_ne hy
  rintro k (⟨u,v,h⟩|⟨u,v,h⟩)
  · exact ⟨(u,j),(v,j), fun a => h a.1⟩
  · exact ⟨(i,u),(i,v), fun a => h a.2⟩

lemma supp_of_dvd (hy : y ≠ 0) (h : x ∣ y) : x.supp ⊆ y.supp := by
  obtain ⟨z,rfl⟩ := h
  rw [supp_mul (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]
  exact Set.subset_union_left

lemma supp_map (f : S → S') (x : Obj K S) : (map f x).supp = f '' x.supp := by
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨r,rfl⟩ := x.exists_rep
    rw [supp_obj h, ← Raw.map_obj, supp_obj (by rwa [Raw.map_obj,Ne,map_eq_zero])]
    exact Layout.supp_map _ _

end Obj

/-! ### Wires and labels -/

namespace Raw

variable (K)

variable (a b : S) [Finite X]

variable [Finite I]

lemma map_label (g : S → S') (f : I → S) :
    (label K f X).map g = label K (g ∘ f) X := by
  refine congrArg (fun L => of L (shared I X K))
    (show (Layout.shared f X).map g = .shared (g ∘ f) X from ?_)
  simp [Layout.shared]

end Raw

/-! ### Base change -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_FlexTopology
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pointwise topology for flexible prices

Here the field and absolute value are fixed. The object `TensorPrice.Raw` is
used just as an index set of placed tensors.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
open OAI.NumberTheory.Transcendence Tensor Schanuel.TensorPrice Set Topology

variable {S K X : Type} [Field K] {v : AbsoluteValue K ℝ}

open Filter

lemma isClosedEmbedding_pointwise :
    IsClosedEmbedding (pointwise (S := S) (v := v)) where
  toIsEmbedding := isEmbedding_pointwise
  isClosed_range := by
    refine isClosed_iff_frequently.mpr fun y hy => ?_
    let l := comap (pointwise (v := v)) (𝓝 y)
    have : l.NeBot := comap_neBot_iff_frequently.2 hy
    have t : Tendsto pointwise l (𝓝 y) := tendsto_comap
    have m : Price.Model l (fun _ => @id K) := by constructor <;> simp
    exact ⟨m.flexPrice (w := fun _ => v) (fun _ => .of_forall fun _ => rfl) id
      (fun L T => y (.of L T))
      (fun L T => tendsto_pi_nhds.mp t (.of L T)), rfl⟩

/-- A closed set of flexible prices that is bounded above at each tensor is compact. -/
lemma isCompact_of_bddAbove {C : Set (FlexPrice S v)} (hc : IsClosed C)
    (h : ∀ {X : Type} [Finite X] (L : Layout S X) (T : X → K),
      ∃ z, ∀ p ∈ C, p.val L T ≤ z) :
    IsCompact C := by
  choose hi bdd using fun T : Raw K S => h T.lay T.val
  exact (isClosedEmbedding_pointwise.isCompact_preimage
    (isCompact_univ_pi fun T => isCompact_Icc (a := ⊥) (b := hi T))).of_isClosed_subset hc
      (fun p hp T _ => ⟨bot_le, bdd T p hp⟩)

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Admissible
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Admissible flexible prices

For given cold price H and nonarchimedean absolute value v, we are
looking for prices dominated by the cost. Before establishing shared
label and direct-sum laws, we work with flexible prices satisfying
the sharp sum inequality. We show these admissible flexible prices
form a compact set and use multiplicative envelope extraction
to construct points in it.

Key result: we can choose such a point p and approximate a given
nonzero tensor T in the following way, for large n:
a cheaper tensor (than T^n, by δ per factor in H-price)
plus error at most exp(n*(p(T)-H(T)+2δ)).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor Flat Filter

variable {K : Type} [Field K] (H : ColdPrice K) {v : AbsoluteValue K ℝ}

instance instCompactSpacePoints : CompactSpace (Points H v) := by
  refine isCompact_iff_compactSpace.mp <| FlexPrice.isCompact_of_bddAbove ?_
    (fun L T => ⟨_, fun p hp => hp.1 L T⟩)
  change IsClosed {p : FlexPrice Plane v | Admissible H p}
  simp only [Admissible, BelowCost, FlexPrice.Fold, Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter ?_ (isClosed_iInter fun s => isClosed_iInter fun hs => ?_)
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..) continuous_const
  · repeat' refine isClosed_iInter fun _ => ?_
    exact isClosed_le (FlexPrice.continuous_val ..)
      ((continuous_soft (H.width_nonneg s hs)).comp (continuous_pi fun _ =>
        FlexPrice.continuous_val ..))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Score
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula inequality for admissible flexible prices

Fix the setting for the product formula inequality: a cold price
with the height property, a finite set of finite places, and a
positive thermal parameter.

Our point space consists of a choice of admissible flexible price
for each selected place. Assertions provided by the height property,
applied to the decompositions coming from `exists_approx`, imply
that each nonzero integral test tensor gives a score (on our point
space), the desired product formula expression, that wins — i.e.
is nonnegative — somewhere.

This would be enough if our points were actual collections of
`Price`s. As it stands we don't have the direct sum **lower**
bound; in subsequent files we upgrade to that.

Some code for the rescaled absolute value adapted from
`OAI.NumberTheory.Transcendence.Arith.Place.Defs`.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable (C : Setting K)

variable {X Y : Type} [Finite X] [Finite Y]

lemma score_mem (L : Layout Plane X) {T : X → K} (hT : T ≠ 0)
    (ht : ∀ x, IsIntegral ℤ (T x)) :
    C.score L T ∈ C.scores := ⟨_, inferInstance, L, T, hT, ht, rfl⟩

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_ThermalPrice_CompactSelection
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
## A simultaneous selection trick with no measures

Continuous scores f on a compact space of solutions. We can find a
solution with nonnegative score. Furthermore we can simultaneously
saturate all spendable nonpositive penalties, where to score_approx a penalty
it suffices to dominate a score approximately *on adding translates*.

Convolution supplies the additivity trick.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

namespace ScoreSystem

variable {A : Type*} [AddCommMonoid A] {X : Type*} (E : ScoreSystem A X)

variable [TopologicalSpace X] [CompactSpace X]

lemma pick {f} (cf : Continuous f) (hf : E.ScoreApprox f) : ∃ x, 0 ≤ f x := by
  obtain ⟨y,_⟩ := E.win E.score.zero_mem
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn ⟨y,trivial⟩ cf.continuousOn
  refine ⟨x, ?_⟩
  by_contra! h
  obtain ⟨I,_,_,a,g,hg,hgf⟩ := hf (-f x / 2) (by linarith)
  obtain ⟨z,hz⟩ := E.win hg
  apply not_lt_of_ge (hz.trans (hgf z))
  refine Finset.sum_neg (fun i _ => ?_) Finset.univ_nonempty
  have : f (E.shift (a i) z) ≤ f x := hx trivial
  linarith

theorem saturate {f} (cf : Continuous f) (hf : E.ScoreApprox f) :
    ∃ x, 0 ≤ f x ∧ ∀ g ∈ E.penalties, g x = 0 := by
  let t (p : E.penalties) : Set X := {x | 0 ≤ f x + p.1 x}
  have htc (p) : IsClosed (t p) := isClosed_le continuous_const (cf.add p.property.2.1)
  have hd : Directed (· ⊇ ·) t := by
    intro p q
    refine ⟨p+q, ?_, ?_⟩ <;> intro x h <;>
      change 0 ≤ f x + (p.1 x + q.1 x) at h <;> change 0 ≤ f x + _ <;>
      linarith [p.property.2.2 x, q.property.2.2 x]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hd
    (fun p => E.pick (cf.add p.property.2.1) (E.add hf p.property.1))
    (fun p => (htc p).isCompact) htc
  have h (g) (hg : g ∈ E.penalties) : 0 ≤ f x + g x := Set.mem_iInter.mp hx ⟨g,hg⟩
  refine ⟨x, by simpa using h _ E.penalties.zero_mem, fun g hg => ?_⟩
  by_contra! he
  obtain ⟨n,hn⟩ := exists_nat_gt (f x / -g x)
  rw [div_lt_iff₀ (neg_pos.mpr ((hg.2.2 x).lt_of_ne he))] at hn
  have := h _ (E.penalties.nsmul_mem hg n)
  rw [Pi.smul_apply, nsmul_eq_mul] at this
  linarith

end ScoreSystem

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Wire
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.compactSpace_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.instCoeFunPriceForallObjReal _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_id _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.comap_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.floorLog_zero _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime_smul _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_exp _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_one _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.valToReal_zero _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_comap _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.abv_ofHom _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire calibration by concatenation

Given a test tensor, we select a point winning on it (the product
formula inequality) while simultaneously attaining the correct
prices on **all wires**, at all places under consideration.

Use the spending trick of
`OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.CompactSelection`.
We have a compact point space and a family of winning-somewhere
scores, both equipped with translation actions. To select such a
point, it suffices to check that the (nonpositive) balance of a wire
is spendable: some sum of translates dominates a score, with
error arbitrarily small per term. Indeed take n copies exactly
end-to-end; the sum dominates the balance of one long wire
because of concatenation and additivity of distance. To pay also
for its archimedean contribution to the score is a bounded
additional cost (independent of n).

Our point transition here differs from using a single
translation-invariant local price; we use an entire compact space
of candidates acted on by all translations.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

variable {K : Type} [Field K]

lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)

namespace FlexPrice

variable {S R : Type} {v : AbsoluteValue K ℝ} (p : FlexPrice S v)

/-- Concatenating wires. -/
lemma wire_triangle (a b c : S) (X : Type) [Finite X] [Nonempty X] :
    p.real (Layout.wire a c X) (wire X K) ≤
      p.real (Layout.wire a b X) (wire X K) + p.real (Layout.wire b c X) (wire X K) := by
  classical
  let := Fintype.ofFinite X
  rw [← WithBot.coe_le_coe, WithBot.coe_add]
  simp only [← p.val_eq_real _ (wire_ne_zero X), ← p.val_tmul]
  exact p.val_le_of_pull_contract (Layout.atom b X)
    (fun ((x, z), y) => ((x, y), (y, z))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.2, h.1.2⟩) (Layout.pure_const ..)
    (by simp) (by simp [wire])

end FlexPrice

namespace Envelope

variable {v : AbsoluteValue K ℝ} {H : ColdPrice K}

namespace Setting

open Schanuel.ThermalPrice

variable [NumberField K] (C : Setting K) {X : Type} [Finite X]

variable (X) [Nonempty X]

private lemma wire_nonpos (a b : Plane) (p : C.Space) (v : C.s) :
    C.gap (Layout.wire a b X) (wire X K) v p ≤ 0 := by
  unfold gap
  rw [sub_nonpos, ← WithBot.coe_le_coe, ← (p v).val.val_eq_real _ (wire_ne_zero X),
    ← C.H.val_eq_real _ (wire_ne_zero X)]
  exact upper (p v).property.1 _ fun _ => by unfold wire; split <;> simp

private lemma wireBal_nonpos (a b : Plane) (p : C.Space) : C.wireBal X a b p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => mul_nonpos_of_nonneg_of_nonpos
    (Arith.Place.weight_pos _).le (C.wire_nonpos ..)

private lemma wire_triangle {a b c : Plane} (h : dist a c = dist a b + dist b c)
    (p : C.Space) :
    C.wireBal X a c p ≤ C.wireBal X a b p + C.wireBal X b c p := by
  have he (x y : Plane) : C.H.real (Layout.wire x y X) (wire X K) =
      dist x y * Real.log (Nat.card X) := by rw [FlexPrice.real, val_wire]; rfl
  unfold wireBal balance
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.place.weight_pos.le
  unfold gap
  rw [he, he, he, h, add_mul, ← add_sub_add_comm]
  exact sub_le_sub ((p v).val.wire_triangle ..) le_rfl

private lemma wire_chain (a d : Plane) (p : C.Space) (n : ℕ) :
    C.wireBal X a (a + n • d) p ≤
      ∑ i : Fin n, C.wireBal X a (a + d) (C.shift (i.val • d) p) := by
  induction n with
  | zero => rw [Fintype.sum_empty]; exact C.wireBal_nonpos ..
  | succ n ih =>
    have he : a + d + n • d = a + (n + 1) • d := by rw [succ_nsmul']; abel
    have h : dist a (a + (n + 1) • d) =
        dist a (a + n • d) + dist (a + n • d) (a + (n + 1) • d) := by
      have hnorm (m : ℕ) : ‖m • d‖ = m * ‖d‖ := by
        simpa only [Nat.cast_smul_eq_nsmul] using norm_smul_of_nonneg (Nat.cast_nonneg m) d
      rw [dist_self_add_right, dist_self_add_right, ← he, dist_add_right, dist_self_add_right,
        hnorm, hnorm]
      push_cast
      rw [add_mul, one_mul]
    rw [Fin.sum_univ_castSucc]
    refine (C.wire_triangle X h p).trans (add_le_add ih (le_of_eq ?_))
    unfold wireBal
    rw [C.balance_shift]
    simp [Layout.wire, he]

private lemma wire_penalty (a b : Plane) :
    C.wireBal X a b ∈ C.scoreSystem.penalties := by
  refine ⟨?_, C.continuous_balance .., C.wireBal_nonpos X a b⟩
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨_, (add_sub_cancel a b).symm⟩
  intro ε hε
  obtain ⟨n, hn, h⟩ := exists_nat_gt (max 0 (C.t * Price.arch (wire X K) / ε))
    |>.imp (fun _ hn => max_lt_iff.mp hn)
  have : NeZero n := ⟨(show 0 < n from by exact_mod_cast hn).ne'⟩
  refine ⟨Fin n, inferInstance, inferInstance, (fun i => i.val • d), _,
    C.score_mem (Layout.wire a (a + n • d) X) (wire_ne_zero X) ?_, fun p => ?_⟩
  · intro x
    unfold wire
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact add_le_add (C.wire_chain X a d p n) ((div_lt_iff₀ hε).mp h).le

/-- Win on a test while simultaneously attaining wire prices. -/
theorem exists_wire_tight {Y : Type} [Finite Y] (L : Layout Plane Y)
    {T : Y → K} (hT : T ≠ 0) (ht : ∀ y, IsIntegral ℤ (T y)) :
    ∃ p : C.Space, 0 ≤ C.score L T p ∧ ∀ v, WireTight C.H (p v).val := by
  obtain ⟨p, hp, sat⟩ := C.scoreSystem.saturate (C.continuous_score L T)
    (C.scoreSystem.score_approx (C.score_mem L hT ht))
  refine ⟨p, hp, fun v a b J _ _ => ?_⟩
  rw [(p v).val.val_eq_real _ (wire_ne_zero J), C.H.val_eq_real _ (wire_ne_zero J),
    WithBot.coe_eq_coe]
  have h := sat _ (C.wire_penalty J a b)
  unfold wireBal balance at h
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun w _ =>
    mul_nonpos_of_nonneg_of_nonpos w.val.place.weight_pos.le (C.wire_nonpos ..))] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (h v (Finset.mem_univ _))).resolve_left
    v.val.place.weight_pos.ne')

end Setting
end Envelope
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Price_Width
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sharing at half the perimeter

A common variable on the vertices of a polygon can be supplied at cost
(half the perimeter) times its size in bits. Our proof goes through
a simple wire *degeneration*.

Amplify and break the variable into (intercept, slope). Choose one closing
edge and send slope across that edge. On the remaining path, on edge j send
"intercept + j * slope". This by itself would admit inconsistent choices of
the variable; to repair it, penalize the square of the deviation of the slope
read at each vertex from the closing-edge slope. The *total* penalty can be
priced into local factors by telescoping (thus no need to communicate the
closing-edge slope to everyone). In the limit only the diagonal survives.

We expose here the resulting `Width` API, including the important case of
a triangle. We also provide the `Band` API for simple network upper
bounds via delivering information to a site.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S X Y I J : Type}
variable [PseudoMetricSpace S]
open scoped Classical

/-! ### Sharing restrictions -/

/-! ### Specializing a Laurent weighting -/

/-! ### Intercept-slope construction -/

/-! ### Amplification -/

variable {n : ℕ}

/-! ### Short polygons -/

theorem tp_triple (a b c : S) (X : Type) [Finite X] :
    TP (Layout.triple a b c X) (triple X ℂ) (perim3 a b c * bits X) := by
  have hf : (Layout.triple a b c X).Local (Layout.shared ![a,b,c] X)
      (fun x => ![x.1,x.2.1,x.2.2]) := by
    intro _ _ _ h i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  refine (((width_triangle a b c).tp _ ?_ X).pull hf).congr ?_
  · intro i; fin_cases i <;> simp
  · intro x
    simp [triple,shared,Fin.forall_fin_succ]
    grind

/-! ### Band: delivering data to a site

For network upper bounds where a site requires several inputs at once and
indices are moved among sites.
-/

/-! ### Finiteness and closedness -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Spec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label-price obstruction

Shared tensor input for arithmetic transfer in the six papers.
This interface is a qualitative (asymptotic) version of the
modular-approximation bound for shared labels (Theorem 6.4 of
the robust Euclidean paper), for the labels we need (wires and
triples), with an ℓ¹ hypothesis.

`TP` is our upper-bound predicate. We prove directly that
asymptotic discounts as below are impossible, without having to
choose one universal price function.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor

namespace IsTarget

variable {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}

theorem pow (h : IsTarget L Y w) (n : ℕ) :
    IsTarget (L.pow n) (tpow Y n) (w * n) := by
  simpa [mul_comm] using IsTarget.pi fun _ : Fin n => h

theorem finite (h : IsTarget L Y w) : Finite X := by
  induction h with
  | wire => infer_instance
  | triple => infer_instance
  | prod => infer_instance
  | pi => infer_instance
  | reindex _ e => exact Finite.of_equiv _ e.symm

theorem zero_or_one (h : IsTarget L Y w) (x : X) : Y x = 0 ∨ Y x = 1 := by
  induction h with
  | wire => unfold Tensor.wire; split <;> simp
  | triple => unfold Tensor.triple; split <;> simp
  | prod _ _ iT iU =>
    rw [tmul_apply]
    rcases iT x.1 with e | e
    · exact .inl (by rw [e, zero_mul])
    rw [e, one_mul]
    exact iU _
  | @pi I _ A _ T _ _ ih =>
    rw [tpi_apply]
    by_cases he : ∃ i, T i (x i) = 0
    · obtain ⟨i, hi⟩ := he
      exact .inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    · exact .inr (Finset.prod_eq_one fun i _ =>
        (ih i (x i)).resolve_left fun hi => he ⟨i, hi⟩)
  | reindex _ e _ hU ih => rw [hU]; exact ih (e _)

end IsTarget

theorem Wires.isTarget (W : Wires Plane) : IsTarget W.layout (W.tensor ℂ) W.cost :=
  .pi fun _ => .wire ..

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Envelope_Close
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Thermalization of the height bound

The height obstruction plus TP upper bound yield the desired
product formula at each field of interest (for the very same cold
price).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence.Tensor

variable {K : Subfield ℂ}

variable [NumberField K]

/-- Product formula from height and TP upper bound. -/
theorem thermalize (H : ColdPrice K) (height : H.height) (htp : H.tpUpper) :
    H.ProductFormulaAt (RingHom.id K) := by
  intro X _ L T hT h s t ht
  let C : Setting K := ⟨H, height, s, t, ht⟩
  obtain ⟨p, hp, hw⟩ := C.exists_wire_tight L hT h
  exact ⟨C.samples htp p hw, hp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_Restrict
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Field restriction of prices
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

variable {S K A X : Type} [Field K] [Field A] {W : Finset S → ℝ}
    {v : AbsoluteValue A ℝ} {w : AbsoluteValue K ℝ}

variable [Finite X]

lemma ColdPrice.restrict_val (P : ColdPrice A) (i : K →+* A)
    (L : Layout Plane X) (T) :
    (P.restrict i).val L T = P.val L (i ∘ T) := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : Profile) {X I : Type} [Fintype I]

variable [Finite X]

variable (ht : v.Tight) (hv : Score.Conic v) {K : Subfield ℂ}

private lemma tpUpper : ((cold v ht hv).restrict K.subtype).tpUpper := by
  intro X _ L T p hp
  rw [ColdPrice.restrict_val]
  change fee v _ _ ≤ _
  rcases isEmpty_or_nonempty X with h | h
  · simp [fee_empty]
  rw [← expBot_le_expBot, exp_fee, expBot_coe, mul_comm,
    ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact ht.good.tp hp

private lemma archOnly [NumberField K] (hf : ThermalPrice.Height K v) :
    ArchOnly ((cold v ht hv).restrict K.subtype) := by
  intro X _ L T hT hi hall
  let := Fintype.ofFinite X
  have : Nonempty X := (Function.ne_iff.mp hT).nonempty
  let H := (cold v ht hv).restrict K.subtype
  have hice : ThermalPrice.ice v L (K.subtype ∘ T) = H.real L T := by
    have h : K.subtype ∘ T ≠ 0 := by simpa [funext_iff] using hT
    apply WithBot.coe_eq_coe.mp
    rw [← H.val_eq_real L hT]
    exact (fee_eq_log _ _ h).symm
  have hmean : ∑ _σ : K →+* ℂ, (-1 + 0 : ℝ) < 0 :=
    Finset.sum_neg (by simp) Finset.univ_nonempty
  apply hf L T hT hi (fun _ => -1) 0 1 zero_lt_one hmean
  refine Filter.Eventually.of_forall fun n => ?_
  obtain ⟨E, Z, heq, he, hz⟩ := hall n
  dsimp only
  constructor
  · -- cheap perturbation at infinity
    intro σ
    refine ⟨E, ?_, ?_⟩
    · rw [heq, add_sub_cancel_left, hice, ← exp_fee]
      exact expBot_strictMono.monotone hz
    · simpa only [ThermalPrice.eu, archEu_mk, mul_neg_one] using he (.mk σ)
  · -- trivial dyadic bound using integrality
    refine ⟨tpow T n, ?_, 0, 1, odd_one, by simp, fun x => ?_⟩
    · rw [sub_self, show K.subtype ∘ (0 : (Fin n → X) → K) = 0 from funext (by simp), v.zero]
      positivity
    · simp only [neg_zero, zpow_zero, mul_one, Nat.cast_one]
      exact IsIntegral.prod _ (fun i _ => hi (x i))

/-- Supply cold prices with the purely archimedean obstruction,
from the tensor height obstruction. -/
theorem exists_of_heightObstruction (hp : TensorHeight.HeightObstruction)
    (K : Subfield ℂ) [NumberField K] (h : Complex.I ∈ K) :
    ∃ H : ColdPrice K, ArchOnly H ∧ H.tpUpper := by
  obtain ⟨v', ht', hv', hf⟩ := hp K h
  exact ⟨_, archOnly v' ht' hv' hf, tpUpper v' ht' hv'⟩

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Basic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

variable {K S S' S'' I X Y : Type} [Field K]

open Filter Topology
open scoped Pointwise

namespace Price

variable (p : Price K S)

lemma prod {J : Type*} (s : Finset J) (f : J → Obj K S) (h : ∀ i ∈ s, f i ≠ 0) :
    p (∏ i ∈ s, f i) = ∑ i ∈ s, p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      p.mul h.1 (Finset.prod_ne_zero_iff.mpr h.2), ih h.2]

lemma prod_le {J : Type*} (s : Finset J) (f : J → Obj K S) :
    p (∏ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  by_cases h : ∏ i ∈ s, f i = 0
  · rw [h,p.zero]
    exact Finset.sum_nonneg fun _ _ => p.nonneg _
  exact (p.prod _ _ (Finset.prod_ne_zero_iff.mp h)).le

lemma ρ_of {x} (h : x ≠ 0) : p.ρ x = 2 ^ p x := ite_eq_right h

@[simp] lemma ρ_mul (x y) : p.ρ (x*y) = p.ρ x * p.ρ y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [p.ρ_of (mul_ne_zero hx hy), p.ρ_of hx, p.ρ_of hy, p.mul hx hy,
    Real.rpow_add (by norm_num : (0:ℝ)<2)]

end Price

/-! ### Changing the sites and scale -/

namespace Price

variable (p : Price K S)

@[simp] lemma width_pull [Finite I] (f : S' → S) (g : I → S') :
    (p.pull f).width g = p.width (f ∘ g) := by
  simp only [width,pull_apply]
  rw [← Raw.map_obj,Raw.map_label]

/-! ### Pointwise topology -/

end Price

/-! ### Main interface -/

/-! ### High-level API -/

variable [Laws]

lemma buy_of_prices [Finite S] [Nonempty S] (x : Obj K S)
    (V : Set (Obj K S)) (hV : V.Finite) (hl : Live V)
    (h : ∀ p : Price K S, ∃ y ∈ V, p x ≤ p y) :
    AsymptoticSpan x V := by
  have t := Laws.compare ({x,1} : Set (Obj K S)) V
    ((Set.finite_singleton _).insert _) ⟨1,by simp,one_ne_zero⟩ hV hl
    (by
      rintro p _ (rfl | rfl)
      · exact h p
      · obtain ⟨y,hy,_⟩ := hl
        exact ⟨y,hy,p.one.le.trans (p.nonneg y)⟩)
  have e : ⇑(Obj.map id) = id (α := Obj K S) := funext Obj.map_id
  specialize t S id 1 x
  rw [e, Set.image_id, pow_one] at t
  specialize t (by simp) 1 x (by rw [one_mul])
  simpa using t

namespace Price

variable (p : Price K S)

lemma add_le [Finite X] (L : Layout S X) (t u : X → K)
    {I} [Finite I] (g : I → S) (h : L.supp ⊆ Set.range g) :
    p (Raw.of L (t + u)).obj ≤ max (p (Raw.of L t).obj) (p (Raw.of L u).obj) + p.width g := by
  obtain ⟨j,b⟩ := Laws.summation p L (fun b : Bool => if b then t else u) g h
  have e : bits Bool = 1 := by norm_num [bits]
  rw [e,mul_one] at b
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true] at b
  apply b.trans
  split
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

end Price

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Duality
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Dual bounds for words of tensors
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

section DualBound

variable {A B : Set (Obj K S)} {c b c' b' : ℝ}
variable {x : Obj K S}

lemma DualBound.prune (h : DualBound A c b x)
    (g : ∀ y ∈ A, y ≠ 0 → y.supp ⊆ x.supp → y ∈ B) :
    DualBound B c b x := by
  by_cases z : x = 0
  · exact z.symm ▸ DualBound.zero B c b
  intro X _ L t e
  obtain ⟨W,hw,hA,h⟩ := h _ _ _ e
  refine ⟨W.filter (· ≠ 0),
    (Nat.cast_le.mpr (Finset.card_filter_le ..)).trans hw,
    ?_,fun f ht r => h f ht ?_⟩
  · intro w hwi
    obtain ⟨hm,hz⟩ := Finset.mem_filter.mp hwi
    refine g _ (hA _ hm) (Raw.obj_ne.mpr hz) ?_
    subst x
    rw [Obj.supp_obj z]
    exact Obj.supp_obj_le _
  · intro w hm
    by_cases hz : w = 0
    · simp [hz]
    · exact r w (Finset.mem_filter.mpr ⟨hm,hz⟩)

lemma Tests.mono [Fintype X] {L : Layout S X} {t : X → K}
    (h : Tests A c b L t) (hab : A ⊆ B) (hc : c' ≤ c) (hb : b ≤ b') :
    Tests B c' b' L t :=
  (h.ticket.mono hab hc hb) _ _ _ rfl

end DualBound

/-! ### Alphabet combinatorics -/

section

variable {A B : Alpha K S} {x y : Obj K S} {m n : ℕ}

lemma Alpha.generators_finite (h : A.Finite) : A.generators.Finite :=
  (h.inter_of_left _).image _

lemma words_iff :
    x ∈ Words A m ↔ (Multiplicative.ofAdd m,x) ∈ Submonoid.closure A.generators := by
  constructor
  · intro h
    refine word_induction h ?_ ?_ ?_
    · exact Submonoid.one_mem _
    · exact fun i x hi hx => Submonoid.subset_closure ⟨(i,x),⟨hx,hi⟩,rfl⟩
    · exact fun _ _ _ _ h g => Submonoid.mul_mem _ h g
  · intro h
    refine Submonoid.closure_induction (motive := fun i _ => i.2 ∈ Words A i.1.toAdd) ?_ ?_ ?_ h
    · rintro _ ⟨⟨i,x⟩,⟨hx,hi⟩,rfl⟩
      exact word_single hx hi
    · exact word_one
    · exact fun _ _ _ _ h g => word_mul h g

end

/-! ### Product of tickets -/

/-! ### Exact-cost tickets -/

/-! ### Descending support on positive words -/

lemma Obj.leftInverse_map {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (Obj.map (K:=K) g) (Obj.map f) :=
  fun x => by rw [Obj.map_map, h.id, Obj.map_id]

lemma Alpha.finite_pre {A : Alpha K S'} {f : S → S'} {g : S' → S}
    (ha : A.Finite) (h : Function.LeftInverse g f) : (A.pre f).Finite := by
  refine (ha.image (fun p => (p.1,Obj.map g p.2))).subset ?_
  rintro ⟨n,x⟩ hx
  exact ⟨(n,Obj.map f x),hx, Prod.ext rfl (Obj.leftInverse_map h _)⟩

lemma word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} (hx : x ≠ 0) {A : Alpha K S'} {m : ℕ}
    (w : Obj.map f x ∈ Words A m) : x ∈ Words (A.pre f) m := by
  obtain ⟨I,_,l,o,hl,ho,len,e⟩ := w
  refine ⟨I,inferInstance,l,fun i => Obj.map g (o i),hl,?_,len,
    by rw [← map_prod,e]; exact Obj.leftInverse_map h _⟩
  intro i
  have sup : (o i).supp ⊆ (Obj.map f x).supp :=
    Obj.supp_of_dvd (by simpa using hx)
      (by rw [← e]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
  rw [Obj.supp_map] at sup
  have fi : Set.EqOn (f ∘ g) id (o i).supp := by
    intro a ha
    obtain ⟨_,_,rfl⟩ := sup ha
    exact congrArg f (h _)
  change (l i,Obj.map f (Obj.map g (o i))) ∈ A
  rw [Obj.map_map,Obj.map_congr fi,Obj.map_id]
  exact ho _

lemma DualBound.unmap {A : Set (Obj K S')} {B : Set (Obj K S)}
    {x : Obj K S} {f : S → S'} {c b : ℝ}
    (t : DualBound A c b (Obj.map f x))
    (g : ∀ y : Obj K S, y ≠ 0 → Obj.map f y ∈ A → y ∈ B) :
    DualBound B c b x := by
  let D := {y | Obj.map f y ∈ A}
  have u : DualBound D c b x :=
    fun _ _ L w e => t _ (L.map f) w (congrArg (Obj.map f) e)
  exact u.prune fun y h z _ => g y z h

lemma DualBound.word_unmap {f : S → S'} {g : S' → S}
    (h : Function.LeftInverse g f)
    {x : Obj K S} {A : Alpha K S'} {m : ℕ} {c b : ℝ}
    (t : DualBound (Words A m) c b (Obj.map f x)) :
    DualBound (Words (A.pre f) m) c b x :=
  t.unmap (fun _ z => TensorPrice.word_unmap h z)

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Composition
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: amortized splicing and transactions

This file proves the part of the interface called `Laws.splice`,
and develops properties of transactions preparing for separation.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

variable {A B C : Alpha K S} {r : ℝ} {m : ℕ} {x : Obj K S}

variable {U V W : Set (Obj K S)}

lemma AsymptoticSpan.res (h : ∃ y ∈ V, y.Res x) : AsymptoticSpan x V := by
  rw [buy_iff]
  apply Single.rate
  rw [zero_mul]
  apply Single.atom _ one_pos
  exact show ∃ y ∈ V ^ 1, y.Res x by simpa

lemma words_pad {k : ℕ} (hk : 0 < k) : Words A m ⊆ Words (pad k A) (k*m) := by
  rintro x ⟨I,_,l,w,hl,hw,rfl,rfl⟩
  exact ⟨I,inferInstance,fun i => k*l i,w,fun i => Nat.mul_pos hk (hl i),
    fun i => ⟨_,hw i,rfl⟩,(Finset.mul_sum ..).symm,rfl⟩

/-! ### Transactions -/

lemma Dominated.map (h : Dominated U V) (f : S → S') :
    Dominated (Obj.map f '' U) (Obj.map f '' V) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,hy,g⟩ := h hx
  exact ⟨_,⟨_,hy,rfl⟩,g.map _⟩

lemma Dominated.of_sub (h : U ⊆ V) : Dominated U V :=
  fun _ a => ⟨_,h a,.refl _⟩

lemma Dominated.pow (h : Dominated U V) (n : ℕ) : Dominated (U^n) (V^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]; exact Dominated.of_sub Set.Subset.rfl
  | succ n ih =>
    rw [pow_succ,pow_succ]
    rintro _ ⟨_,a,_,b,rfl⟩
    obtain ⟨_,p,g⟩ := ih a
    obtain ⟨_,q,j⟩ := h b
    exact ⟨_,Set.mul_mem_mul p q,g.mul j⟩

lemma Dominated.tx (h : Dominated U V) : AsymptoticOrder U V := by
  intro _ _ _ f m x hx s z g
  obtain ⟨y,hy,r⟩ := (h.map f).pow m hx
  exact AsymptoticSpan.res ⟨_,Set.mul_mem_mul (Set.mem_singleton _) hy,
    ((Obj.Res.refl _).mul r).trans g⟩

lemma AsymptoticOrder.of_sub (h : U ⊆ V) : AsymptoticOrder U V := (Dominated.of_sub h).tx

lemma AsymptoticOrder.smaller {U' : Set (Obj K S)} (h : AsymptoticOrder U V) (g : U' ⊆ U) : AsymptoticOrder U' V :=
  fun _ _ _ f n x hx => h _ f n x (Set.pow_subset_pow_left (Set.image_mono g) hx)

/-! ### Exact sum-of-restrictions tickets -/

/-! ### Clearing a catalyst -/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSupDistrib _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSupDistrib _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

variable {R : A → A → Prop} {u x y z a b : A}

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

/-! ### Normalization in a total preorder -/

omit [SemilatticeSup A] in
lemma IsPowerUnit.mono {S} (hu : IsPowerUnit R u) (h : R ≤ S) : IsPowerUnit S u :=
  fun x =>
    let ⟨n, hn⟩ := hu x
    ⟨n, h _ _ hn⟩

/-! ### Comparison -/

lemma Compatible.weak_separate [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ¬ catalytic R x y) : ∃ v, IsPrice R v ∧ v u = 1 ∧ v y ≤ v x := by
  let bad a b := a = x ∧ b = y
  have hd : BadDirected bad := by
    rintro a b c d ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, fun _ _ => or_self_iff.mp⟩
  obtain ⟨S, hs, hRS, hbad⟩ := hR.exists_total hd (by rintro _ _ ⟨rfl, rfl⟩; exact h)
  have hn := hbad x y ⟨rfl, rfl⟩
  have hns : ¬ S u 1 := by
    intro he
    obtain ⟨m, hm⟩ := hu x
    have g := hs.pow m he
    rw [one_pow] at g
    exact hn (hs.trans (hRS _ _ hm) (hs.trans g (hs.one_le _)))
  obtain ⟨v, hv, hvu⟩ := hs.normalize (hu.mono hRS) hns
  exact ⟨v, hv.weaken hRS, hvu, hv.mono ((hs.total x y).resolve_left hn)⟩

lemma Compatible.catalytic_comparison [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) : catalytic R (x ^ m) (y ^ m * u) := by
  by_contra hn
  obtain ⟨v, hv, hvu, hle⟩ := hR.weak_separate hu hn
  rw [hv.mul, hvu, hv.pow, hv.pow] at hle
  exact not_lt_of_ge hle (lt_add_of_le_of_pos
    (mul_le_mul_of_nonneg_left (h v hv) (Nat.cast_nonneg _)) zero_lt_one)

/-- Tropical comparison principle. -/
theorem Compatible.iterates [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (h : ∀ v, IsPrice R v → v x ≤ v y) (m : ℕ) :
    ∃ j : ℕ, 0 < j ∧ R (x ^ (m * j)) (y ^ (m * j) * u ^ j) := by
  obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu (hR.catalytic_comparison hu h (m * 2))
  have hi := hk (k + 1)
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc m, mul_assoc, ← pow_add] at hi
  exact ⟨2 * (k + 1), by omega, hR.trans hi (hR.mul_left _ (hR.pow_mono _ (by omega)))⟩

/-! ### Price extension -/

/-! ### Special cases of extension -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorPrice_Menu
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# TensorPrice: the menu semiring.

`Menu` is a bundled finite live set
of objects (zeros harmless; live = at least one nonzero).
We connect to the earlier tropical duality.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

open Tensor
open scoped Classical

open Filter Topology
open scoped Pointwise

variable {K S S' I X : Type} [Field K]

namespace Menu

variable {x y : Obj K S}

lemma mul_mem {m n : Menu K S} (hx : x ∈ m) (hy : y ∈ n) : x*y ∈ m*n :=
  Set.mul_mem_mul hx hy

lemma mem_map {f : S → S'} {m : Menu K S} {y : Obj K S'} :
    y ∈ map f m ↔ ∃ x ∈ m, Obj.map f x = y := Iff.rfl

end Menu

namespace Price

lemma pay_continuous (m : Menu K S) : Continuous (fun p : Price K S => p.pay m) :=
  Continuous.finset_sup'_apply _ fun _ _ => continuous_eval _

variable (p : Price K S) {x : Obj K S}

lemma pay_nonneg (m : Menu K S) : 0 ≤ p.pay m :=
  let ⟨x,h⟩ := m.nonempty; (p.nonneg x).trans (p.le_pay h)

lemma pay_le_pay {m n : Menu K S} :
    p.pay m ≤ p.pay n ↔ ∀ x ∈ m, ∃ y ∈ n, p x ≤ p y := by
  obtain ⟨y,hy,_,e⟩ := p.pay_achieve n
  refine ⟨fun h _ hx => ⟨y,hy,(p.le_pay hx).trans (h.trans e.le)⟩, fun h =>
    p.pay_le.mpr (fun x hx => ?_)⟩
  obtain ⟨_,hz,k⟩ := h x hx
  exact k.trans (p.le_pay hz)

lemma pay_tx {m n : Menu K S} (h : AsymptoticOrder (m : Set (Obj K S)) n) : p.pay m ≤ p.pay n :=
  p.pay_le_pay.mpr (fun _ hx =>
    p.tx n.finite n.live (h.smaller (Set.singleton_subset_iff.mpr hx)))

lemma pay_mono : Monotone p.pay :=
  fun _ _ h => p.pay_tx (AsymptoticOrder.of_sub h)

@[simp] lemma pay_mul (m n : Menu K S) : p.pay (m*n) = p.pay m + p.pay n := by
  apply le_antisymm
  · rw [pay_le]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (p.mul_le x y).trans (add_le_add (p.le_pay hx) (p.le_pay hy))
  · obtain ⟨x,hx,zx,ex⟩ := p.pay_achieve m
    obtain ⟨y,hy,zy,ey⟩ := p.pay_achieve n
    rw [ex,ey,← p.mul zx zy]
    exact p.le_pay (Menu.mul_mem hx hy)

@[simp] lemma pay_sup (m n : Menu K S) : p.pay (m ⊔ n) = max (p.pay m) (p.pay n) := by
  refine le_antisymm (p.pay_le.mpr ?_)
    (max_le (p.pay_mono le_sup_left) (p.pay_mono le_sup_right))
  rintro x (h | h)
  · exact le_max_of_le_left (p.le_pay h)
  · exact le_max_of_le_right (p.le_pay h)

/-- Prices induce tropical prices. -/
lemma tropical : Tropical.IsPrice Menu.R p.pay := ⟨p.pay_tx, p.pay_mul, p.pay_sup⟩

@[simp] lemma pay_one : p.pay 1 = 0 := p.tropical.one

@[simp] lemma pay_pow (m : Menu K S) (n : ℕ) : p.pay (m^n) = n * p.pay m :=
  p.tropical.pow _ _

@[simp]
lemma pay_pull (f : S' → S) (m : Menu K S') :
    (p.pull f).pay m = p.pay (Menu.map f m) := by
  refine le_antisymm ((p.pull f).pay_le.mpr (fun x hx => ?_)) (p.pay_le.mpr ?_)
  · rw [pull_apply]
    exact p.le_pay (Menu.mem_map.mpr ⟨x,hx,rfl⟩)
  · rintro _ ⟨_,hx,rfl⟩
    exact (p.pull f).le_pay hx

lemma ext_pay {p q : Price K S} (e : ∀ m, p.pay m = q.pay m) : p = q := by
  ext x
  by_cases h : x = 0
  · simp [h]
  · simpa using e (Menu.single x h)

end Price

/-! ### Unbundling tropical prices

A nonzero singleton sub-menu achieves the menu price: throw
away zero, then induct on the remaining possibilities.
-/

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Boundary
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.Hom.t2Space_an _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Boundary coupons

We allow all three resources to be menus.
A penalty is obtained by a difference of pay functions,
zero at a reference price but arbitrarily high away from it
(on a normalized cross section outside a neighborhood).
Contrast also `Tensor/Flat/Compact` on probes.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open TensorPrice
open Filter Topology

set_option maxHeartbeats 50000

variable {K S : Type} [Field K]

private lemma separate_of_lt {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (x : Menu K S) (lt : p.pay x < q.pay x) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨r, hr, lr⟩ := exists_rat_btwn
    ((div_lt_div_iff_of_pos_right pos).mpr lt)
  let a : ℚ≥0 := ⟨r, by
    exact_mod_cast (div_nonneg (p.pay_nonneg _) pos.le).trans hr.le⟩
  have ad : (0:ℝ) < a.den := by exact_mod_cast a.den_pos
  rw [show (r:ℝ) = (a:ℝ) by simp [a], NNRat.cast_def] at hr lr
  rw [div_lt_div_iff₀ pos ad] at hr
  rw [div_lt_div_iff₀ ad pos] at lr
  refine ⟨x^a.den, base^a.num, ?_, ?_⟩
  · rwa [p.pay_pow, p.pay_pow, mul_comm]
  · rwa [q.pay_pow, q.pay_pow, ← same, mul_comm _ (q.pay x)]

private lemma separate {p q : Price K S} (base : Menu K S)
    (same : p.pay base = q.pay base) (pos : 0 < p.pay base)
    (ne : p ≠ q) :
    ∃ y z : Menu K S, p.pay y < p.pay z ∧ q.pay z < q.pay y := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Price.ext_pay ne)
  rcases lt_or_gt_of_ne hx with lt|gt
  · exact separate_of_lt base same pos x lt
  obtain ⟨y, z, h, g⟩ := separate_of_lt base same.symm (pos.trans_eq same) x gt
  exact ⟨z, y, g, h⟩

theorem penalty (p : Price K S) (base : Menu K S) (pos : 0 < p.pay base)
    {R : Set (Price K S)} (compact : IsCompact R)
    (norm : ∀ q ∈ R, q.pay base = p.pay base)
    (away : p ∉ R)
    {f : Price K S → ℝ} (cont : Continuous f) :
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ R, f q ≤ q.pay y - q.pay x := by
  refine compact.induction_on (p:=fun s =>
    ∃ x y : Menu K S, p.pay x = p.pay y ∧ (∀ q : Price K S, q.pay x ≤ q.pay y) ∧
      ∀ q ∈ s, f q ≤ q.pay y - q.pay x) ?_ ?_ ?_ ?_
  · exact ⟨1, 1, rfl, fun _ => le_rfl, by simp⟩
  · rintro s t le ⟨x,y,h,g,k⟩
    exact ⟨x,y,h,g, fun _ hq => k _ (le hq)⟩
  · rintro s t ⟨x,y,h,g,k⟩ ⟨x',y',h',g',k'⟩
    refine ⟨x*x', y*y', by simp [h,h'], fun q => ?_, fun q hq => ?_⟩
    · rw [q.pay_mul, q.pay_mul]
      exact add_le_add (g _) (g' _)
    · rw [q.pay_mul, q.pay_mul]
      rcases hq with hq | hq
      · linarith only [k _ hq, g' q]
      · linarith only [k' _ hq, g q]
  · intro q hq
    obtain ⟨y,x,h,g⟩ := separate base (norm q hq).symm pos (by rintro rfl; contradiction)
    obtain ⟨n, hn⟩ := exists_nat_gt (f q / (q.pay y - q.pay x))
    rw [div_lt_iff₀ (by exact sub_pos.mpr g), mul_sub] at hn
    let z := x^n ⊔ y^n
    have loc : f q < q.pay z - q.pay (x^n) := by
      simp only [z, q.pay_sup, q.pay_pow]
      exact hn.trans_le (sub_le_sub (le_max_right ..) le_rfl)
    refine ⟨{q | f q < q.pay z - q.pay (x^n)}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt cont ((Price.pay_continuous z).sub
          (Price.pay_continuous (x^n)))).mem_nhds loc),
      x^n, z, ?_, fun q => q.pay_mono le_sup_left, fun _ e => le_of_lt e⟩
    simp only [z, p.pay_sup, p.pay_pow]
    exact (max_eq_left (mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg n))).symm

variable [Finite S]

private lemma ruler_pay (p : Price K S) : p.pay ruler = p.width id :=
  p.pay_single _

private lemma width_cont : Continuous (fun p : Price K S => p.width id) :=
  Price.continuous_eval _

namespace BoundaryBound

variable {p : Price K S} {U : Set (Price K S)} {γ R : ℝ} {D C Y : Menu K S}

lemma unscale {t : ℝ} (ht : 0 < t) (h : BoundaryBound U γ R D C Y (p.scale t ht.le)) :
    BoundaryBound U γ R D C Y p := by
  rcases h with ⟨u, hu, mem, d, y⟩ | ⟨d,y⟩
  · left
    have eq : p.scale (u*t) (mul_pos hu ht).le =
        (p.scale t ht.le).scale u hu.le := by
      ext
      simp [mul_assoc]
    refine ⟨u*t, mul_pos hu ht, by rwa [eq], ?_, ?_⟩
    · simpa only [Price.pay_scale, mul_assoc] using d
    · simpa only [Price.pay_scale, mul_assoc] using y
  · right
    simp only [Price.pay_scale, Price.width_scale] at d y
    refine ⟨(mul_le_mul_iff_right₀ ht).mp d, (mul_le_mul_iff_right₀ ht).mp ?_⟩
    rwa [mul_add, mul_left_comm t R]

variable [Laws]

lemma all {w : ℝ} (hw : 0 < w) (h : ∀ q : Price K S, q.width id = w → BoundaryBound U γ R D C Y q)
    (p : Price K S) : BoundaryBound U γ R D C Y p := by
  rcases (p.width_nonneg id).eq_or_lt with he | hp
  · have zero : p = 0 := by
      ext x
      rw [Price.zero_apply]
      apply le_antisymm _ (p.nonneg _)
      obtain ⟨r, rfl⟩ := x.exists_rep
      exact (Laws.cost p r id (by simp)).trans (by rw [← he, zero_mul])
    right
    rw [← he, zero]
    simp
  · exact unscale (div_pos hw hp)
      (h _ (by rw [Price.width_scale, div_mul_cancel₀ _ hp.ne']))

end BoundaryBound

private lemma compact_slice [Laws] (w : ℝ) :
    IsCompact {p : Price K S | p.width id = w} :=
  (Laws.compact (fun _ _ => w)).of_isClosed_subset
    (isClosed_eq width_cont continuous_const)
    (fun p hp a b => (Laws.d_width p id a b).trans (le_of_eq hp))

omit [Finite S] in
private lemma seed_coupon (p : Price K S) {γ : ℝ} (hg : 0 ≤ γ)
    {a b : S} (one : p.d a b = 1) :
    ∃ d c y : Menu K S, p.pay y < p.pay d ∧
      p.pay d < p.pay c + (γ - 1) ∧ p.pay c + (γ - 10) < p.pay y := by
  let A := Menu.single (Raw.edge K a b (Fin 2)).obj (Raw.edge_ne _ _ _ _)
  have anchor : p.pay A = 1 := (p.pay_single _).trans one
  refine ⟨A^(⌊γ⌋₊+1), A^4, A^⌊γ⌋₊, ?_⟩
  simp only [p.pay_pow, anchor, mul_one, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  exact ⟨lt_add_one _, by linarith only [Nat.floor_le hg],
    by linarith only [Nat.lt_floor_add_one γ]⟩

theorem coupons [Laws] (p : Price K S) {a b : S} (one : p.d a b = 1)
    {U : Set (Price K S)} (mem : U ∈ 𝓝 p)
    {γ : ℝ} (hg : 0 ≤ γ) (R : ℝ) :
    ∃ D C Y : Menu K S, p.pay Y < p.pay D ∧ ∀ q, BoundaryBound U γ R D C Y q := by
  have pos : 0 < p.width id :=
    (lt_of_lt_of_eq zero_lt_one one.symm).trans_le (Laws.d_width p id a b)
  obtain ⟨d,c,y, gap, hd, hy⟩ := seed_coupon p hg one
  let near := U ∩ {q | q.pay d < q.pay c + (γ - 1) ∧ q.pay c + (γ - 10) < q.pay y}
  have near_mem : near ∈ 𝓝 p := by
    refine inter_mem mem (inter_mem ?_ ?_)
    · exact (isOpen_lt (Price.pay_continuous d)
        ((Price.pay_continuous c).add continuous_const)).mem_nhds hd
    · exact (isOpen_lt ((Price.pay_continuous c).add continuous_const)
        (Price.pay_continuous y)).mem_nhds hy
  obtain ⟨N, sub, opn, pin⟩ := mem_nhds_iff.mp near_mem
  have cont : Continuous (fun q : Price K S =>
      max (q.pay d - q.pay c) (q.pay c + R*q.width id - q.pay y)) :=
    ((Price.pay_continuous d).sub (Price.pay_continuous c)).max
      (((Price.pay_continuous c).add (continuous_const.mul width_cont)).sub
        (Price.pay_continuous y))
  obtain ⟨x,z, eq, mono, big⟩ := penalty p ruler (by rwa [ruler_pay])
    ((compact_slice (p.width id)).diff opn)
    (fun _ h => by rw [ruler_pay, ruler_pay]; exact h.1) (fun h => h.2 pin) cont
  refine ⟨d*x*x, c*x*z, y*z*z, ?_, BoundaryBound.all pos (fun q norm => ?_)⟩
  · simp only [p.pay_mul, eq]
    linarith only [gap]
  · by_cases h : q ∈ N
    · obtain ⟨mem, low, high⟩ := sub h
      left
      have e : q.scale 1 zero_le_one = q := by ext; simp
      refine ⟨1, zero_lt_one, by rwa [e], ?_, ?_⟩
      · simp only [q.pay_mul, one_mul]
        linarith only [low, mono q]
      · simp only [q.pay_mul, one_mul]
        linarith only [high, mono q]
    · obtain ⟨low, high⟩ := max_le_iff.mp (big q ⟨norm,h⟩)
      right
      simp only [q.pay_mul]
      exact ⟨by linarith only [low], by linarith only [high]⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_FiniteGeneration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite generation and grouping words into blocks
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Multiplicative
variable {M : Type*} [CommMonoid M]

/-- Gordan's lemma, here with a single inequality. -/
theorem fg_cut (w : M →* Multiplicative ℤ) {P : Submonoid M} (hP : P.FG) :
    (cut w P).FG := by
  obtain ⟨s, rfl⟩ := hP
  -- Use multiplicity vectors on s plus a slot for leftover weight.
  let G := Multiplicative (Option s → ℕ)
  have : WellQuasiOrderedLE G := inferInstanceAs (WellQuasiOrderedLE (Option s → ℕ))
  let eval : G →* M :=
    { toFun := fun x => ∏ a : s, (a:M) ^ (toAdd x (some a))
      map_one' := by simp [G]
      map_mul' := by
        intro x y
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun _ _ => pow_add .. }
  let balance : G →* Multiplicative ℤ :=
    { toFun := fun x => ofAdd (toAdd x none)
      map_one' := rfl
      map_mul' := by
        intro x y
        exact congrArg ofAdd (Int.natCast_add ..) }
  suffices cut w (Submonoid.closure s) =
      Submonoid.map eval ((w.comp eval).eqLocusM balance) by
    rw [this]
    exact (Submonoid.fg_eqLocusM ..).map _
  ext x
  constructor
  · rintro ⟨hx, hw⟩
    obtain ⟨n, _, hn⟩ := Submonoid.mem_closure_finset.mp hx
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hw
    let v : G := ofAdd (fun i => i.elim a (fun j => n j))
    have eq : eval v = x := (s.prod_attach (fun i => i ^ n i)).trans hn
    refine ⟨v, ?_, eq⟩
    change w (eval v) = ofAdd (a:ℤ)
    rw [eq, ← ha]
    rfl
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Submonoid.prod_mem _ fun a _ => pow_mem
      (Submonoid.subset_closure a.property) _, ?_⟩
    change w (eval v) = balance v at hv
    rw [hv]
    exact Int.natCast_nonneg _

variable {A : Type*}

namespace Batch

variable {P : M → Set A → ℝ → Prop} (h : Batch P)
include h

theorem pow {x s b} (hx : P x s b) (n : ℕ) :
    P (x ^ n) s (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact h.mono h.one (Set.empty_subset s) le_rfl
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul ih hx

theorem allpowers {x : M} {s : Set A} {b : ℝ} {d : ℕ}
    (hx : P x s b) (hd : 0 < d) (hfree : P (x^d) s 0) :
    ∃ c : ℝ, ∀ n : ℕ, P (x^n) s c := by
  refine ⟨d * max 0 b, fun n => ?_⟩
  rw [← Nat.mod_add_div n d, pow_add, pow_mul]
  refine h.mono (h.mul (h.pow hx _) (h.pow hfree _)) Set.Subset.rfl ?_
  rw [mul_zero, add_zero]
  exact mul_le_mul_of_nonneg (Nat.cast_le.mpr (Nat.mod_lt n hd).le)
    (le_max_right _ _) (Nat.cast_nonneg _) (le_max_left _ _)

private theorem uniformly_finset
    (U : Finset M)
    (g : ∀ x ∈ U,
      ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ n : ℕ, P (x^n) s b) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ),
      ∀ x ∈ Submonoid.closure (U : Set M), P x s b := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty, Submonoid.closure_empty]
    refine ⟨∅, Set.finite_empty, 0, ?_⟩
    rintro _ rfl
    exact h.one
  | insert x s hx ih =>
    obtain ⟨u, hu, b, p⟩ := g x (Finset.mem_insert_self ..)
    obtain ⟨v, hv, c, q⟩ := ih fun y hy => g y (Finset.mem_insert_of_mem hy)
    refine ⟨u ∪ v, hu.union hv, b+c, fun a ha => ?_⟩
    obtain ⟨n, _, rfl⟩ := Submonoid.mem_closure_finset.mp ha
    rw [Finset.prod_insert hx]
    exact h.mul (h.mono (p _) Set.subset_union_left le_rfl)
      (h.mono (q _ (Submonoid.prod_mem _ fun y hy =>
        pow_mem (Submonoid.subset_closure hy) _)) Set.subset_union_right le_rfl)

/-- Given evidence for each generator and cost-free evidence for
some positive power of each generator, each with some finite stock
of tokens, get uniform overhead and stock for all words. -/
theorem uniformly {U : Set M} (hf : U.Finite)
    (single : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (b : ℝ), P x s b)
    (large : ∀ x ∈ U, ∃ (s : Set A) (_ : s.Finite) (n : ℕ), 0 < n ∧ P (x^n) s 0) :
    ∃ (s : Set A) (_ : s.Finite) (b : ℝ), ∀ x ∈ Submonoid.closure U, P x s b := by
  rw [← hf.coe_toFinset]
  refine h.uniformly_finset _ fun x hx => ?_
  have hx' : x ∈ U := hf.mem_toFinset.mp hx
  obtain ⟨s, hs, b, p⟩ := single x hx'
  obtain ⟨t, ht, n, hn, q⟩ := large x hx'
  exact ⟨s ∪ t, hs.union ht,
    h.allpowers (h.mono p Set.subset_union_left le_rfl) hn
      (h.mono q Set.subset_union_right le_rfl)⟩

end Batch

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Signs
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor

variable {S X Y : Type} [Fintype X] [Fintype Y]

variable {I : Type} [Fintype I]

omit [Fintype X] in
private theorem tintSign (f : I → X → ℂ) (s : Finset X) :
    ∃ σ : X → ℤ, (∀ x, σ x = 1 ∨ σ x = -1) ∧
      ∑ i, ‖∑ x ∈ s, σ x * f i x‖ ^ 2 ≤ ∑ i, ∑ x ∈ s, ‖f i x‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simp⟩
  | @insert x s hx ih =>
    obtain ⟨σ, hσ, h⟩ := ih
    let z (i) := ∑ y ∈ s, σ y * f i y
    obtain ⟨e, he, h'⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
        ∑ i, ‖z i + e * f i x‖ ^ 2 ≤ ∑ i, ‖z i‖ ^ 2 + ∑ i, ‖f i x‖ ^ 2 := by
      by_contra! bad
      have p := bad 1 (Or.inl rfl)
      have m := bad (-1) (Or.inr rfl)
      simp only [Int.cast_one, one_mul, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at p m
      have a := Finset.sum_congr (s₁ := Finset.univ) rfl
        (fun i _ => parallelogram_law_with_norm ℂ (z i) (f i x))
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib] at a
      linarith only [p, m, a]
    let τ (y) := if y = x then e else σ y
    refine ⟨τ, fun y => ?_, ?_⟩
    · unfold τ; split
      · exact he
      · exact hσ y
    have t (i) : ∑ y ∈ insert x s, τ y * f i y = z i + e * f i x := by
      rw [Finset.sum_insert hx, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun y hy => ?_
        have : y ≠ x := by rintro rfl; exact hx hy
        simp [τ, this]
      · simp [τ]
    simp only [t, Finset.sum_insert hx, Finset.sum_add_distrib]
    rw [add_comm]
    exact h'.trans (add_le_add_left h _)

private theorem tintMask [DecidableEq X] (f : I → X → ℂ)
    (n : ℕ) (s : Finset X) (hs : s.card < 2 ^ n) :
    ∃ c : Fin n → ℤ, ∃ d : Fin n → X → ℤ,
      (∀ x, ∑ j, c j * d j x = if x ∈ s then 1 else 0) ∧
      ∀ j, ∑ i, ‖∑ x, d j x * f i x‖ ^ 2 ≤ ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  induction n generalizing s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff, Finset.card_eq_zero] at hs
    exact ⟨0, 0, by simp [hs], fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨σ, hσ, h⟩ := tintSign f s
    let d₀ (x) := if x ∈ s then σ x else 0
    obtain ⟨e, t, ht, ht'⟩ : ∃ (e : ℤ) (t : Finset X), t.card < 2 ^ n ∧ ∀ x,
        e * d₀ x + 2 * (if x ∈ t then 1 else 0) = (if x ∈ s then 1 else 0) := by
      rw [pow_succ] at hs
      have a := Finset.card_filter_add_card_filter_not (s := s) (fun x => σ x = 1)
      by_cases b : (s.filter fun x => σ x = 1).card < 2 ^ n
      · refine ⟨-1, _, b, fun x => ?_⟩
        by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
      refine ⟨1, s.filter fun x => ¬ σ x = 1, by omega, fun x => ?_⟩
      by_cases hx : x ∈ s <;> rcases hσ x with u|u <;> simp [d₀, hx, u]
    obtain ⟨c, d, hc, hd⟩ := ih t ht
    refine ⟨Fin.cons e (fun j => 2 * c j), Fin.cons d₀ d, fun x => ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum, hc, ht']
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.cons_zero]
        have a (i) : ∑ x, d₀ x * f i x = ∑ x ∈ s, σ x * f i x := by
          simp [d₀, apply_ite Int.cast, ite_mul]
        simp only [a]
        refine h.trans (Finset.sum_le_sum fun i _ => ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => sq_nonneg _
      · simpa only [Fin.cons_succ] using hd j

theorem tint_atom (s : S) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion (Layout.atom s X) n := by
  classical
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := tintMask f n Finset.univ h
  exact ⟨c, d, by simpa using hc, fun j => ⟨(Layout.at_atom s _).pure, hd j⟩⟩

variable {L : Layout S X} {M : Layout S Y}

/-- Sequential tinting. -/
theorem SignExpansion.prod {a b} (h : SignExpansion L a) (k : SignExpansion M b) :
    SignExpansion (L.prod M) (b * a) := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k (I × X) (fun z y => f z.1 (z.2, y))
  let g (j) (i) (x) := ∑ y, d j y * f i (x, y)
  choose u v hu hv using (fun j => h I (g j))
  let C (p : Fin b × Fin a) := c p.1 * u p.1 p.2
  let D (p : Fin b × Fin a) := tmul (v p.1 p.2) (d p.1)
  let e := finProdFinEquiv (m := b) (n := a)
  refine ⟨(fun j => C (e.symm j)), (fun j => D (e.symm j)), ?_, ?_⟩
  · rintro ⟨x, y⟩
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    have row (m n) : C (m, n) * D (m, n) (x, y) =
        (c m * d m y) * (u m n * v m n x) := by
      unfold C D tmul
      ring
    simp_rw [row, ← Finset.mul_sum, hu, mul_one]
    exact hc y
  · intro j
    dsimp only
    rcases e.symm j with ⟨m, n⟩
    refine ⟨(hv m n).1.tmul (hd m).1, ?_⟩
    have row (i) : ∑ z, D (m, n) z * f i z = ∑ x, v m n x * g m i x := by
      rw [Fintype.sum_prod_type]
      simp [D, g, Int.cast_mul, mul_assoc, Finset.mul_sum]
    simp_rw [row, Fintype.sum_prod_type]
    refine (hv m n).2.trans ?_
    simpa only [Fintype.sum_prod_type] using (hd m).2

theorem SignExpansion.pull {b} (k : SignExpansion M b) (e : X ≃ Y) (he : L.Local M e) :
    SignExpansion L b := by
  intro I _ f
  obtain ⟨c, d, hc, hd⟩ := k I (fun i y => f i (e.symm y))
  refine ⟨c, fun j x => d j (e x), fun x => hc _, fun j => ⟨(hd j).1.pull he, ?_⟩⟩
  simpa only [← e.sum_comp, Equiv.symm_apply_apply] using (hd j).2

theorem tint_subsingleton [Subsingleton X] : SignExpansion L 1 := by
  intro I _ f
  refine ⟨fun _ => 1, fun _ _ => 1, by simp, fun j => ⟨L.pure_const _, ?_⟩⟩
  rcases isEmpty_or_nonempty X with _|_
  · simp
  · let : Unique X := {default := Classical.ofNonempty, uniq := fun _ => Subsingleton.elim ..}
    simp

theorem tint_pi {A : I → Type} [∀ i, Fintype (A i)] [DecidableEq I]
    (D : ∀ i, Layout S (A i)) {b} (h : ∀ i, SignExpansion (D i) b) :
    SignExpansion (Layout.pi D) (b ^ Fintype.card I) := by
  generalize hn : Fintype.card I = n
  induction n generalizing I with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp hn
    rw [pow_zero]
    exact tint_subsingleton
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have hc : Fintype.card {j // j ≠ i} = n := by
      change Fintype.card {j // ¬ j = i} = n
      rw [Fintype.card_subtype_compl, hn]
      simp
    apply ((h i).prod (ih (fun j : {j // j ≠ i} => D j.val) (fun j => h _) hc)).pull
      (Equiv.piSplitAt i A)
    exact fun _ _ _ e => ⟨e i, fun j => e j.val⟩

theorem tint [Fintype S] [Nonempty X] (L : Layout S X) (n) (h : Fintype.card X < 2 ^ n) :
    SignExpansion L (n ^ Fintype.card S) := by
  classical
  let (s : S) := Fintype.ofFinite (L.Leg s)
  have h' (s) : Fintype.card (L.Leg s) < 2 ^ n :=
    lt_of_le_of_lt (Fintype.card_le_of_surjective _ (L.coord_surjective s)) h
  exact (tint_pi _ (fun s => tint_atom s n (h' s))).pull L.legEquiv L.local_legEquiv

variable {K : Type} [Field K] [Fintype S]

/-- Decompose the power of a pure tensor into polynomially many pure
indicator tensors. -/
theorem mask_pow {m : X → K} (hm : L.Pure m) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (n+1) ^ Fintype.card X ∧
    ∃ c : B → K, ∃ mask : B → (Fin n → X) → ℤ,
      (∀ z, tpow m n z = ∑ i, c i * mask i z) ∧
      (∀ i, (L.pow n).Pure (mask i)) ∧
      (∀ i z, mask i z = 0 ∨ mask i z = 1) := by
  classical
  obtain ⟨r, f, hf, h⟩ := hm.factor Finset.univ (by simp)
  let g (z : Fin n → X) (s : S) := ∏ j, f s (z j)
  have hpow (z) : tpow m n z = r ^ n * ∏ s, g z s := by
    rw [tpow_apply]
    simp_rw [h]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_comm]
  -- Mask out each possible tuple `g z`. These are determined by histograms
  -- (as in Tensor/Dual/Symmetric).
  let B : Type := Set.range g
  let := Fintype.ofFinite B
  let hit (z) : B := ⟨g z, z, rfl⟩
  let mask (i : B) (z) : ℤ := if i = hit z then 1 else 0
  refine ⟨B, inferInstance, ?_, fun i => r ^ n * ∏ s, i.val s, mask, fun z => ?_,
    fun i => ?_, by intros; unfold mask; split <;> simp⟩
  · choose p hp using (fun i : B => i.property)
    have inj : Function.Injective (fun i => wordType (p i)) := by
      intro i j e
      obtain ⟨σ, hσ⟩ := perm_of_wordType_eq e
      apply Subtype.ext
      rw [← hp, ← hp]
      funext s
      exact Fintype.prod_equiv σ _ _ fun k => congrArg (f s) (hσ k).symm
    simpa using Fintype.card_le_of_injective _ inj
  · rw [hpow, Finset.sum_eq_single_of_mem (hit z) (Finset.mem_univ _) (by
      intro i _ hi
      simp [mask, hi])]
    simp [mask, hit]
  · let gate (s : S) (z) : ℤ := if i.val s = g z s then 1 else 0
    refine ⟨Finset.univ, 1, gate, ?_, fun z => ?_⟩
    · intro s x y e
      have hxy : g x s = g y s := Finset.prod_congr rfl fun j _ => hf s _ _ (e j)
      simp [gate, hxy]
    · rw [one_mul]
      unfold mask
      split
      · next he => subst i; simp [gate, hit]
      · next hne =>
        have hneq : ¬ ∀ s, i.val s = g z s := fun e => hne (Subtype.ext (funext e))
        obtain ⟨s, hs⟩ := not_forall.mp hneq
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)).symm

private theorem tint_pow [Nonempty X] (L : Layout S X) (n : ℕ) :
    SignExpansion (L.pow n) ((n + 1) ^ (Fintype.card X * Fintype.card S)) := by
  rw [pow_mul]
  apply tint
  rw [Fintype.card_fun, Fintype.card_fin]
  calc
    _ ≤ 2 ^ (Fintype.card X * n) := by rw [pow_mul]; gcongr; exact Nat.lt_two_pow_self.le
    _ < _ := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, add_comm _ 1, add_comm n 1]
      exact_mod_cast one_add_mul_le_pow (a := (n : ℤ)) (by omega) (Fintype.card X)

/-- Decompose a restriction kernel at a power into a linear combination
of few digit kernels benign on a given stack: Frobenius cost at most
square root of **output** dimension.

First mask (decompose the kernel power, before applied to anything,
as a combination of pure indicator masks). Then tint with respect to
the masked input, stacked also over all output coordinates.
-/
theorem benign_power [Nonempty X] {m : X × Y → K}
    (hm : (L.prod M).Pure m) (n : ℕ) (f : I → (Fin n → X) → ℂ) :
    ∃ (J : Type) (_ : Fintype J),
      Fintype.card J ≤ (n + 1) ^ (Fintype.card (X × Y) + Fintype.card X * Fintype.card S) ∧
      ∃ (c : J → K) (d : J → (Fin n → X) × (Fin n → Y) → ℤ),
        (∀ x y, ∏ j, m (x j, y j) = ∑ b, c b * d b (x, y)) ∧
        ∀ b, ((L.pow n).prod (M.pow n)).Pure (d b) ∧
          ∑ i, ∑ y, ‖∑ x, f i x * d b (x, y)‖ ^ 2 ≤
            Fintype.card (Fin n → Y) * ∑ i, ∑ x, ‖f i x‖ ^ 2 := by
  obtain ⟨B, tB, hB, r, mask, hmask, hpur, hd⟩ := mask_pow hm n
  let g (b : B) (z : I × (Fin n → Y)) (x) :=
    f z.1 x * mask b (fun j => (x j, z.2 j))
  choose c d hc h using (fun b => tint_pow L n _ (g b))
  let J := B × Fin ((n + 1) ^ (Fintype.card X * Fintype.card S))
  let D (a : J) (z : (Fin n → X) × (Fin n → Y)) :=
    d a.1 a.2 z.1 * mask a.1 (fun j => (z.1 j, z.2 j))
  refine ⟨J, inferInstance, ?_, (fun a => r a.1 * c a.1 a.2), D,
    fun x y => ?_, fun a => ⟨?_, ?_⟩⟩
  · simpa [J, pow_add] using Nat.mul_le_mul_right
      ((n+1) ^ (Fintype.card X * Fintype.card S)) hB
  · rw [Fintype.sum_prod_type]
    refine (hmask (fun j => (x j, y j))).trans (Finset.sum_congr rfl fun b _ => ?_)
    have one : (1 : K) = ↑(∑ t, c b t * d b t x) := by rw [hc, Int.cast_one]
    rw [← mul_one (r b), one, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [D, Int.cast_mul, mul_assoc]
  · exact ((h a.1 a.2).1.pull ((L.pow n).local_fst (M.pow n))).mul
      ((hpur a.1).pull (fun s _ _ e j => ⟨e.1 j, e.2 j⟩))
  · have act (i y x) : f i x * D a (x, y) = d a.1 a.2 x * g a.1 (i, y) x := by
      simp only [D, g, Int.cast_mul] <;> ring
    simp_rw [act]
    have cost := (h a.1 a.2).2
    simp only [Fintype.sum_prod_type] at cost
    refine cost.trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (Finset.sum_le_sum fun y _ =>
      (show ∑ x, ‖g a.1 (i, y) x‖ ^ 2 ≤ ∑ x, ‖f i x‖ ^ 2 from
        Finset.sum_le_sum fun x _ => ?_)).trans (by simp)
    rcases hd a.1 (fun j => (x j, y j)) with e|e
    · simp [g, e]
    · simp [g, e]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Local
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instIsAlgClosedClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local and global estimates

For the height obstruction we use all Archimedean embeddings, charging
log Frobenius norm there, and just one extra column, dyadic, charging
(integral) levels of entrywise divisibility, localized away from odd
denominators. All rates in bits.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor
variable {K : Type} [Field K]

namespace DyadicBound

variable {x y : K} {a b : ℝ}

lemma mono (hx : DyadicBound a x) (h : a ≤ b) : DyadicBound b x := by
  obtain ⟨k, hk, d⟩ := hx
  exact ⟨k, hk.trans h, d⟩

lemma zero : DyadicBound a (0 : K) :=
  ⟨⌊a⌋, Int.floor_le _, 1, odd_one, by simp [isIntegral_zero]⟩

lemma of_int (h : IsIntegral ℤ x) : DyadicBound 0 x :=
  ⟨0, by simp, 1, odd_one, by simpa⟩

lemma neg (hx : DyadicBound a x) : DyadicBound a (-x) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  exact ⟨k, hk, d, hd, by rw [neg_mul, neg_mul]; exact h.neg⟩

variable [CharZero K]

lemma mul (hx : DyadicBound a x) (hy : DyadicBound b y) :
    DyadicBound (a+b) (x*y) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  obtain ⟨l, hl, e, he, h'⟩ := hy
  refine ⟨k+l, by rw [Int.cast_add]; exact add_le_add hk hl, d*e, hd.mul he, ?_⟩
  rw [zpow_add₀ (by norm_num), Nat.cast_mul, mul_mul_mul_comm x y,
    mul_mul_mul_comm (x * _) (y * _)]
  exact h.mul h'

lemma at_floor (hx : DyadicBound a x) :
    ∃ d : ℕ, Odd d ∧ IsIntegral ℤ (x * 2 ^ ⌊a⌋ * d) := by
  obtain ⟨k, hk, d, hd, h⟩ := hx
  have := Int.le_floor.mpr hk
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ⌊a⌋ = k + n := ⟨(⌊a⌋-k).toNat, by omega⟩
  refine ⟨d, hd, ?_⟩
  rw [hn, zpow_add₀ (by norm_num), zpow_natCast, ← mul_assoc, mul_right_comm]
  exact h.mul ((show IsIntegral ℤ (2:K) by simpa using isIntegral_natCast (B:=K) 2).pow _)

lemma add (hx : DyadicBound a x) (hy : DyadicBound a y) : DyadicBound a (x+y) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  obtain ⟨e, he, h'⟩ := hy.at_floor
  refine ⟨⌊a⌋, Int.floor_le _, d*e, hd.mul he, ?_⟩
  rw [add_mul, add_mul, Nat.cast_mul, ← mul_assoc, mul_comm (d:K) e, ← mul_assoc (y * _)]
  exact (h.mul (isIntegral_natCast _)).add (h'.mul (isIntegral_natCast _))

lemma sum {I : Type*} (s : Finset I) (f : I → K) (h : ∀ i ∈ s, DyadicBound a (f i)) :
    DyadicBound a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

lemma int_floor (hx : DyadicBound a x) (hi : IsIntegral ℤ x) :
    IsIntegral ℤ (x * 2 ^ ⌊a⌋) := by
  obtain ⟨d, hd, h⟩ := hx.at_floor
  let n := (-⌊a⌋).toNat
  have co := (Nat.coprime_two_right.mpr hd).pow_right n
  have h' : IsIntegral ℤ (x * 2 ^ ⌊a⌋ * (2:K)^n) := by
    rw [mul_assoc, ← zpow_natCast (2:K) n, ← zpow_add₀ (by norm_num)]
    refine hi.mul ?_
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ ⌊a⌋ + n by unfold n; omega)
    rw [hm, zpow_natCast]
    simpa using isIntegral_natCast (B:=K) (2^m)
  have e := Nat.gcd_eq_gcd_ab d (2^n)
  rw [co] at e
  have e' := congrArg (Int.cast : ℤ → K) e
  push_cast at e'
  rw [← mul_one (x * _), e', mul_add, ← mul_assoc, ← mul_assoc (x * _) ((2:K)^n)]
  exact (h.mul (isIntegral_intCast _)).add (h'.mul (isIntegral_intCast _))

end DyadicBound

section

variable [NumberField K]

theorem tax_const (x : ℝ) : tax (K:=K) (fun _ => x) = x := by
  unfold tax
  rw [div_eq_iff (by positivity)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem tax_add (u v : LocalIndex K → ℝ) :
    tax (fun t => u t + v t) = tax u + tax v := by
  unfold tax
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem tax_scale (c : ℝ) (u : LocalIndex K → ℝ) :
    tax (fun t => c * u t) = c * tax u := by
  unfold tax
  simp only [← mul_add, ← Finset.mul_sum, mul_div_assoc]

theorem tax_neg_iff (u : LocalIndex K → ℝ) :
    tax u < 0 ↔ ∑ σ, (u (some σ) + u none) < 0 := by
  rw [tax, div_lt_iff₀ (by positivity), zero_mul]

private theorem prod_lb (y : K) (hi : IsIntegral ℤ y) (hy : y ≠ 0) :
    1 ≤ ∏ σ : K →+* ℂ, ‖σ y‖ := by
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ : K →+* ℂ => ‖σ y‖)
      (fun τ => ‖τ y‖) (fun _ => rfl),
    ← norm_prod, ← Algebra.norm_eq_prod_embeddings]
  let z : NumberField.RingOfIntegers K := ⟨y, hi⟩
  rw [show y = z from rfl, ← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr
    (show z ≠ 0 from fun h => hy (congrArg Subtype.val h)))

theorem exit_zero (u : LocalIndex K → ℝ) (x : K) (hi : IsIntegral ℤ x)
    (hu : tax u < 0)
    (ha : ∀ σ : K →+* ℂ, ‖σ x‖ ≤ (2:ℝ) ^ (u (some σ)))
    (hd : DyadicBound (u none) x) : x = 0 := by
  by_contra hx
  refine lt_irrefl (1:ℝ) <| lt_of_le_of_lt
    (prod_lb _ (hd.int_floor hi) (mul_ne_zero hx (zpow_ne_zero _ (by norm_num)))) ?_
  have h : (2:ℝ) ^ (∑ σ, (u (some σ) + u none)) < 1 := by
    rw [← Real.rpow_zero (2:ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ((tax_neg_iff _).mp hu)
  rw [Real.rpow_sum_of_pos (by norm_num)] at h
  refine lt_of_le_of_lt (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun σ _ => ?_) h
  rw [map_mul, norm_mul, map_zpow₀, map_ofNat, norm_zpow, Complex.norm_ofNat,
    ← Real.rpow_intCast, Real.rpow_add (by norm_num)]
  exact mul_le_mul (ha σ)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (Int.floor_le _))
    (by positivity) (by positivity)

end

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem two_add (a b : ℝ) : (2:ℝ) ^ (a+b) = 2 ^ a * 2 ^ b := Real.rpow_add (by norm_num) ..

theorem two_mono {a b : ℝ} (h : a ≤ b) : (2:ℝ) ^ a ≤ 2 ^ b :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

namespace LocalBound

variable {t : LocalIndex K} {σ : K →+* ℂ} {a b : ℝ} {v w : X → K}

theorem neg (h : LocalBound t v a) : LocalBound t (-v) a := by
  cases t with
  | none => exact fun x => (h x).neg
  | some => simpa [LocalBound] using h

theorem mono (h : LocalBound t v a) (e : a ≤ b) : LocalBound t v b := by
  cases t with
  | none => exact fun x => (h x).mono e
  | some =>
    simp only [LocalBound] at h ⊢
    exact h.trans (pow_le_pow_left₀ (by positivity) (two_mono e) _)

theorem comap (h : LocalBound t v a) (e : Y ≃ X) : LocalBound t (v ∘ e) a := by
  cases t with
  | none => exact fun x => h _
  | some =>
    simp only [LocalBound, Function.comp_apply] at h ⊢
    simpa only [← e.sum_comp] using h

theorem entry (h : LocalBound (some σ) v a) (x) :
    ‖σ (v x)‖ ≤ (2:ℝ) ^ a :=
  le_of_sq_le_sq ((Finset.single_le_sum
    (f := fun y => ‖σ (v y)‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans h)
    (by positivity)

variable [CharZero K]

theorem prod {u : Y → K} (h : LocalBound t v a) (k : LocalBound t u b) :
    LocalBound t (tmul v u) (a+b) := by
  cases t with
  | none => exact fun _ => (h _).mul (k _)
  | some =>
    simp only [LocalBound] at h k ⊢
    simp_rw [Fintype.sum_prod_type, tmul_apply, map_mul, norm_mul, mul_pow,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [two_add, mul_pow]
    exact mul_le_mul h k (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

theorem add (h : LocalBound t v a) (k : LocalBound t w a) :
    LocalBound t (v+w) (a+1) := by
  cases t with
  | none => exact fun x => ((h x).add (k x)).mono (by linarith)
  | some σ =>
    simp only [LocalBound, Pi.add_apply, map_add] at h k ⊢
    have p (z u : ℂ) : ‖z+u‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖u‖ ^ 2) :=
      (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) _).trans
        (by nlinarith only [sq_nonneg (‖z‖ - ‖u‖)])
    refine (Finset.sum_le_sum fun _ _ => p ..).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, two_add, Real.rpow_one]
    linarith only [h, k]

end LocalBound

omit [Fintype X] [Fintype Y] in
lemma IntegralEntries.prod {v : X → K} {u : Y → K} (h : IntegralEntries v) (k : IntegralEntries u) :
    IntegralEntries (tmul v u) := fun _ => (h _).mul (k _)

lemma solid_dot {v w : X → K} (h : IntegralEntries v) (k : IntegralEntries w) :
    IsIntegral ℤ (∑ x, v x * w x) :=
  IsIntegral.sum _ (fun x _ => (h x).mul (k x))

open NumberField in
theorem clear [NumberField K] (v : X → K) :
    ∃ z : K, z ≠ 0 ∧ IntegralEntries (z • v) := by
  obtain ⟨b, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (RingOfIntegers K)) v
  refine ⟨algebraMap (RingOfIntegers K) K b.val, ?_, fun x => ?_⟩
  · intro hb
    exact (nonZeroDivisors.ne_zero b.property) (Subtype.ext hb)
  · rw [Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def]
    obtain ⟨y, hy⟩ := h x
    rw [← hy]
    exact y.property

omit [Fintype X] in
theorem IntegralEntries.pow {v : X → K} (h : IntegralEntries v) (n) :
    IntegralEntries (tpow v n) := fun _ => IsIntegral.prod _ (fun _ _ => h _)

theorem IntegralEntries.fits [NumberField K] {v : X → K} (h : IntegralEntries v) :
    ∃ a : ℝ, ∀ t, LocalBound t v a := by
  obtain ⟨c, hc⟩ := (Set.finite_range (fun σ : K →+* ℂ => ∑ x, ‖σ (v x)‖ ^ 2)).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (by norm_num : (1:ℝ)<2)
  refine ⟨n, ?_⟩
  rintro (_|σ)
  · exact fun x => (DyadicBound.of_int (h x)).mono (by positivity)
  · simp only [LocalBound, Real.rpow_natCast]
    refine (hc (Set.mem_range_self σ)).trans (hn.le.trans ?_)
    rw [sq]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem LocalBound.unit [Unique X] (t : LocalIndex K) : LocalBound t (fun _ : X => 1) 0 := by
  cases t with
  | none => exact fun _ => DyadicBound.of_int isIntegral_one
  | some => simp [LocalBound]

theorem LocalBound.pow [CharZero K] {t : LocalIndex K} {v : X → K} {a}
    (h : LocalBound t v a) (n : ℕ) :
    LocalBound t (tpow v n) (n * a) := by
  induction n with
  | zero =>
    rw [show tpow v 0 = (fun _ => 1) by funext; simp, Nat.cast_zero, zero_mul]
    exact unit t
  | succ n ih =>
    let e := (Fin.consEquiv (fun _ : Fin (n+1) => X)).symm
    have eq : tpow v (n+1) = tmul v (tpow v n) ∘ e := by
      funext x
      exact Fin.prod_univ_succ _
    rw [eq, Nat.cast_succ, add_mul, one_mul, add_comm _ a]
    exact (h.prod ih).comap e

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Span
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local expansions and bounds on the span of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {a b a' b' : ℝ} {W W' W'' : WeightTest K S}

namespace LocalExpansion

theorem mono (h : LocalExpansion L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : LocalExpansion L v a' b' W' := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨hv, u, hu.trans ea, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, j, e, g⟩ := h t
  exact ⟨I, tI, hi.trans (two_mono eb), w, j, e,
    fun i => ⟨(g i).1, fun h => ew _ _ ((g i).2 h)⟩⟩

theorem trivial (hv : IntegralEntries v) (h : ∀ t, LocalBound t v a)
    (hw : W (Raw.of L v).obj 0) : LocalExpansion L v a 0 W := by
  refine ⟨hv, (fun _ => a), (tax_const a).le, fun t => ?_⟩
  exact ⟨Unit, inferInstance, by simp, (fun _ => v), (fun _ => 0),
    by simp, fun _ => ⟨by simpa using h t, fun _ => hw⟩⟩

theorem prod (hv : LocalExpansion L v a b W) (hz : LocalExpansion M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    LocalExpansion (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨hv, u, hu, h⟩ := hv
  obtain ⟨hz, u', hu', h'⟩ := hz
  refine ⟨hv.prod hz, _, (tax_add u u').le.trans (add_le_add hu hu'), fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, e, g⟩ := h t
  obtain ⟨J, tJ, hj, w', j, e', g'⟩ := h' t
  refine ⟨I × J, inferInstance, ?_,
    (fun p => tmul (w p.1) (w' p.2)), (fun p => i p.1 + j p.2), fun x => ?_,
    fun p => ⟨?_, ?_⟩⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    simp [Finset.mul_sum]
  · dsimp only
    rw [Int.cast_add, add_add_add_comm]
    exact (g _).1.prod (g' _).1
  · let x := (Raw.of L (w p.1)).obj
    let y := (Raw.of M (w' p.2)).obj
    intro hn
    change x * y ≠ 0 at hn
    exact hw x _ y _ ((g _).2 (left_ne_zero_of_mul hn)) ((g' _).2 (right_ne_zero_of_mul hn)) hn

theorem comap (h : LocalExpansion L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    LocalExpansion M (v ∘ e) a b W := by
  obtain ⟨hv, u, hu, h⟩ := h
  refine ⟨fun y => hv _, u, hu, fun t => ?_⟩
  obtain ⟨I, tI, hi, w, i, f, g⟩ := h t
  refine ⟨I, tI, hi, (fun k => w k ∘ e), i, fun y => f _, fun k => ⟨(g k).1.comap e, ?_⟩⟩
  have eq : (Raw.of M (w k ∘ e)).obj = (Raw.of L (w k)).obj :=
    Raw.obj_eq.mpr (.inl ⟨e, he, fun _ => rfl⟩)
  simpa only [eq] using (g k).2

end LocalExpansion

namespace SpanBound

theorem zero : SpanBound L (0 : X → K) a b W :=
  ⟨Empty, inferInstance, by simp <;> positivity, Empty.elim, Empty.elim,
    by simp, fun i => i.elim⟩

theorem mono (h : SpanBound L v a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : SpanBound L v a' b' W' := by
  obtain ⟨I, tI, hi, c, y, e, g⟩ := h
  exact ⟨I, tI, hi.trans (two_mono eb), c, y, e,
    fun i => (g i).mono (by gcongr) eb ew⟩

theorem prod [Nonempty X] [Nonempty Y]
    (hv : SpanBound L v a b W) (hz : SpanBound M z a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    SpanBound (L.prod M) (tmul v z) (a+a') (b+b') W'' := by
  obtain ⟨I, tI, hi, c, w, e, g⟩ := hv
  obtain ⟨J, tJ, hj, c', w', e', g'⟩ := hz
  refine ⟨I × J, inferInstance, ?_, (fun p => c p.1 * c' p.2),
    (fun p => tmul (w p.1) (w' p.2)), fun x => ?_, fun p => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, two_add]
    exact mul_le_mul hi hj (by positivity) (by positivity)
  · rw [tmul_apply, e, e', Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm ..
  · rw [bits_prod, add_add_add_comm]
    exact (g _).prod (g' _) hw

theorem comap (h : SpanBound L v a b W) (e : Y ≃ X) (he : M.Local L e) :
    SpanBound M (v ∘ e) a b W := by
  obtain ⟨I, tI, hi, c, y, f, g⟩ := h
  refine ⟨I, tI, hi, c, (fun i => y i ∘ e), fun _ => f _, fun i => ?_⟩
  rw [bits_congr e]
  exact (g i).comap e he

theorem liquid (h : SpanBound L v a b W) :
    HasSpanBound (Raw.of L v).obj a b W := by
  intro Y _ M z eq
  rcases Raw.obj_eq.mp eq with ⟨e, he, hz⟩|⟨hz, _⟩
  · rw [show z = v ∘ e from funext hz]
    exact h.comap e he
  · rw [show z = 0 from hz]
    exact zero

end SpanBound

namespace HasSpanBound

variable {x y : Obj K S}

theorem mono (h : HasSpanBound x a b W) (ea : a ≤ a') (eb : b ≤ b')
    (ew : ∀ r j, W r j → W' r j) : HasSpanBound x a' b' W' :=
  fun ⦃_⦄ _ L v e => (h L v e).mono ea eb ew

theorem zero : HasSpanBound (0 : Obj K S) a b W := by
  intro X _ L v e
  rw [show v = 0 from Raw.obj_zero.mp e]
  exact SpanBound.zero

theorem one (hw : W 1 0) : HasSpanBound (1 : Obj K S) 0 0 W := by
  apply SpanBound.liquid (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
  refine ⟨Unit, inferInstance, by simp, (fun _ => 1), (fun _ => (Raw.one K S).val),
    by simp, fun _ => ?_⟩
  rw [bits_subsingleton, add_zero]
  exact LocalExpansion.trivial (fun _ => isIntegral_one) (fun _ => LocalBound.unit _) hw

theorem mul (hx : HasSpanBound x a b W) (hy : HasSpanBound y a' b' W')
    (hw : ∀ r j s i, W r j → W' s i → r*s ≠ 0 → W'' (r*s) (j+i)) :
    HasSpanBound (x*y) (a+a') (b+b') W'' := by
  by_cases e : x*y = 0
  · rw [e]; exact zero
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  have : Nonempty r.X := ⟨(Raw.exists_ne (left_ne_zero_of_mul e)).choose⟩
  have : Nonempty s.X := ⟨(Raw.exists_ne (right_ne_zero_of_mul e)).choose⟩
  exact ((hx r.lay r.val rfl).prod (hy s.lay s.val rfl) hw).liquid

end HasSpanBound

section LocalFinite

open Filter

variable {I : Type*} {V : I → WeightTest K S} {l : Filter I}

/-- Payout eligibility is only needed for finitely many payouts. -/
theorem LocalExpansion.finite_mono (h : LocalExpansion L v a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, LocalExpansion L v a b (V i) := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose J tJ hi w j e g using h
  have eg : ∀ᶠ i in l, ∀ t k,
      (Raw.of L (w t k)).obj ≠ 0 → V i (Raw.of L (w t k)).obj (j t k) := by
    simp only [eventually_all]
    exact fun t k hx => ew _ _ hx ((g t k).2 hx)
  filter_upwards [eg] with i gi
  exact ⟨hv, u, hu, fun t => ⟨J t, tJ t, hi t, w t, j t, e t,
    fun k => ⟨(g t k).1, gi t k⟩⟩⟩

theorem HasSpanBound.finite_mono {x : Obj K S} (h : HasSpanBound x a b W)
    (ew : ∀ r j, r ≠ 0 → W r j → ∀ᶠ i in l, V i r j) :
    ∀ᶠ i in l, HasSpanBound x a b (V i) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨J, tJ, hi, c, y, e, g⟩ := h r.lay r.val rfl
  filter_upwards [eventually_all.mpr fun j => (g j).finite_mono ew] with i gi
  exact SpanBound.liquid (L:=r.lay) (v:=r.val) ⟨J, tJ, hi, c, y, e, gi⟩

end LocalFinite

section DiskExit

variable {c : ℝ} {A : Set (Obj K S)}

/-- From a sufficiently negative-mass vault we can exit with a ticket. -/
theorem LocalExpansion.exit (h : LocalExpansion L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + (b + c + bits X) < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (bits (LocalIndex K) + b) L v := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j e g using h
  let U (t) := Finset.univ.filter fun i =>
    0 ≤ j t i ∧ (Raw.of L (w t i)).obj ≠ 0
  let R (t) := (U t).image (w t)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add, rpow_bits]
    calc
      _ ≤ ∑ t, ((R t).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t : LocalIndex K, (2:ℝ)^b := by
        refine Finset.sum_le_sum fun t _ => le_trans ?_ (hi t)
        exact_mod_cast (Finset.card_image_le.trans (U t).card_le_univ)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro y hy
    obtain ⟨t, _, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨_, hj, hne⟩ := Finset.mem_filter.mp hi
    exact hw _ _ ((g t i).2 hne) hne hj
  · intro f hf hz
    have hf' : IntegralEntries f := fun x => (hf x inferInstance).1
    have eq (t) : ∑ x, f x * v x = ∑ i, ∑ x, f x * w t i x := by
      simp_rw [e t, Finset.mul_sum]
      exact Finset.sum_comm
    have hterm (t i) :
        (∑ x, f x * w t i x = 0) ∨ LocalBound t (w t i) (u t) := by
      rcases lt_or_ge (j t i) 0 with h|h
      · right
        exact (g t i).1.mono (add_le_of_nonpos_right (by exact_mod_cast h.le))
      left
      by_cases hne : (Raw.of L (w t i)).obj = 0
      · rw [show w t i = 0 from Raw.obj_zero.mp hne]
        simp
      exact hz _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _,
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, hne⟩)⟩)
    apply exit_zero (fun t => u t + (b+c+bits X)) _ (solid_dot hf' hv)
    · rw [tax_add, tax_const]
      linarith only [hu, hneg]
    · intro σ
      let t := some σ
      rw [eq t, map_sum]
      calc
        _ ≤ ∑ _i : I t, (2:ℝ)^(bits X) * (2^c * 2^(u t)) := by
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)
          rcases hterm t i with h|h
          · rw [h, map_zero, norm_zero]
            positivity
          rw [map_sum]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (card_le_rpow_bits X)
            (by positivity : 0 ≤ (2:ℝ)^c * 2^(u t)))
          rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
          refine (norm_sum_le ..).trans (Finset.sum_le_sum fun x _ => ?_)
          rw [map_mul, norm_mul]
          exact mul_le_mul ((hf x inferInstance).2 σ) (h.entry x) (by positivity)
            (by positivity)
        _ ≤ (2:ℝ)^b * (2^(bits X) * (2^c * 2^(u t))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hi _) (by positivity)
        _ = _ := by rw [two_add, two_add, two_add]; dsimp [t] <;> ring
    · rw [eq none]
      apply DyadicBound.sum
      intro i _
      rcases hterm none i with h|h
      · rw [h]; exact DyadicBound.zero
      refine DyadicBound.sum _ _ fun x _ =>
        ((DyadicBound.of_int (hf' x)).mul (h x)).mono ?_
      linarith only [hb, hc, bits_nonneg X]

theorem SpanBound.exit (h : SpanBound L v a b W) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hneg : a + b + c + 2 * bits X < 0)
    (hw : ∀ r j, W r j → r ≠ 0 → 0 ≤ j → r ∈ A) :
    Tests A c (b + (bits (LocalIndex K) + b)) L v := by
  obtain ⟨I, tI, hi, d, y, e, g⟩ := h
  choose R small inA test using
    (fun i => (g i).exit hb hc (by linarith only [hneg]) hw)
  refine ⟨Finset.univ.biUnion R, ?_, ?_, ?_⟩
  · rw [two_add]
    calc
      _ ≤ ∑ i, ((R i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _i : I, (2:ℝ)^(bits (LocalIndex K) + b) := Finset.sum_le_sum fun i _ => small i
      _ ≤ _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hi (by positivity)
  · intro z hz
    obtain ⟨i, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact inA i z hz
  · intro f hf hz
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp_rw [mul_left_comm _ (d i), ← Finset.mul_sum]
    rw [test i f hf _, mul_zero]
    exact fun z h => hz z (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩)

end DiskExit

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Powers
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Span bounds for restrictions of tensor powers
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

theorem charge_nonneg (d n) : 0 ≤ charge d n :=
  mul_nonneg (Nat.cast_nonneg _) (bits_nonneg _)

theorem charge_add (d e n) :
    charge (d+e) n = charge d n + charge e n := by
  rw [charge, charge, charge, Nat.cast_add, add_mul]

theorem two_charge (d n) :
    (2:ℝ) ^ charge d n = ↑(n+1 : ℕ) ^ d := by
  rw [charge, mul_comm, Real.rpow_mul_natCast (by norm_num), rpow_bits, Fintype.card_fin]

open Filter in
theorem eventually_charge_le (d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, charge d n ≤ ε * n := by
  filter_upwards [eventually_poly_le d hε] with n hn
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp ((two_charge d n).le.trans hn)

variable {σ : K →+* ℂ}

omit [NumberField K] [Fintype Y] in
private theorem entry_act (d : X × Y → ℤ) (v : X → K) (z : ℂ) (y) :
    z * σ (act d v y) = ∑ x, (z * σ (v x)) * d (x, y) := by
  simp [act, map_sum, map_intCast, mul_assoc, Finset.mul_sum]

private theorem fits_act_none (d : X × Y → ℤ) {v : X → K} {a}
    (h : LocalBound none v a) : LocalBound none (act d v) a := by
  intro y
  refine DyadicBound.sum _ _ fun x _ => ?_
  simpa only [add_zero] using (h x).mul (DyadicBound.of_int (isIntegral_intCast (B:=K) (d (x, y))))

omit [NumberField K] in
private theorem fits_scaled {v : X → K} (a g : ℝ) :
    LocalBound (some σ) v (g+a) ↔
      ∑ x, ‖↑((2:ℝ)^(-a)) * σ (v x)‖ ^ 2 ≤ ((2:ℝ)^g) ^ 2 := by
  simp only [LocalBound, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Finset.mul_sum]
  rw [Real.rpow_neg (by norm_num), inv_pow, inv_mul_le_iff₀ (by positivity), two_add,
    mul_pow, mul_comm (((2:ℝ)^g) ^ 2)]

variable {L : Layout S X} {M : Layout S Y} {v : X → K} {z : Y → K}
variable {W : WeightTest K S}

private theorem liquid_of_tintable {a b c : ℝ}
    (h : LocalExpansion L v a b W)
    (stable : ∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j)
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (tintable :
      ∀ (E : Type) [Fintype E] (f : E → X → ℂ),
        ∃ (B : Type) (_ : Fintype B), Fintype.card B ≤ (2:ℝ) ^ c ∧
        ∃ (p : B → K) (d : B → X × Y → ℤ),
        (∀ y, z y = ∑ i, p i * act (d i) v y) ∧
        ∀ i, (L.prod M).Pure (d i) ∧
          ∑ e, ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2 ≤
            Fintype.card Y * ∑ e, ∑ x, ‖f e x‖ ^ 2) :
    HasSpanBound (Raw.of M z).obj (a + (bits (K →+* ℂ) + b)) (b+c) W := by
  obtain ⟨hv, u, hu, h⟩ := h
  choose I tI hi w j eq g using h
  let E := Σ σ : K →+* ℂ, I (some σ)
  let wt (e : E) : ℝ := u (some e.1) + j (some e.1) e.2
  let f (e : E) (x : X) : ℂ :=
    ↑((2:ℝ)^(-wt e)) * e.1 (w (some e.1) e.2 x)
  obtain ⟨B, tB, hB, p, d, ez, h⟩ := tintable E f
  let r := bits (K →+* ℂ) + b
  let extra := bits Y + r
  have he : 0 ≤ extra := add_nonneg (bits_nonneg _) (add_nonneg (bits_nonneg _) hb)
  have cost : ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ (2:ℝ) ^ r := by
    have little (e : E) : ∑ x, ‖f e x‖ ^ 2 ≤ 1 := by
      have a := (fits_scaled (σ:=e.1) (wt e) 0 (v:=w (some e.1) e.2))
      rw [zero_add, Real.rpow_zero, one_pow] at a
      exact a.mp (g _ _).1
    refine (Finset.sum_le_sum fun e _ => little e).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    unfold E r
    rw [Fintype.card_sigma, Nat.cast_sum, two_add, rpow_bits,
      ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun σ _ => hi _
  have cost' : ↑(Fintype.card Y) * ∑ e, ∑ x, ‖f e x‖ ^ 2 ≤ ((2:ℝ)^extra)^2 := by
    calc
      _ ≤ (2:ℝ)^extra := by
        unfold extra
        rw [two_add]
        exact mul_le_mul_of_nonneg (card_le_rpow_bits Y) cost (by positivity) (by positivity)
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) he)
  apply SpanBound.liquid
  refine ⟨B, tB, hB.trans (two_mono (le_add_of_nonneg_left hb)), p,
    (fun i => act (d i) v), ez, fun i => ?_⟩
  refine ⟨fun y => IsIntegral.sum _ (fun x _ => (hv x).mul (isIntegral_intCast _)),
    (fun t => extra + u t), ?_, fun t => ?_⟩
  · rw [tax_add, tax_const]
    unfold extra r
    linarith only [hu]
  refine ⟨I t, tI t, (hi t).trans (two_mono (le_add_of_nonneg_right hc)),
    (fun k => act (d i) (w t k)), j t, fun y => ?_, fun k => ⟨?_, fun hn => ?_⟩⟩
  · unfold act
    simp_rw [eq t, Finset.sum_mul]
    exact Finset.sum_comm
  · rw [add_assoc]
    cases t with
    | none => exact (fits_act_none _ (g _ k).1).mono (le_add_of_nonneg_left he)
    | some σ =>
      rw [fits_scaled]
      simp_rw [entry_act]
      refine le_trans ?_ ((h i).2.trans cost')
      have e (x) : ↑((2:ℝ)^(-(u (some σ)+ j (some σ) k))) *
          σ (w (some σ) k x) = f ⟨σ, k⟩ x := rfl
      simp_rw [e]
      exact Finset.single_le_sum (f:=fun e =>
        ∑ y, ‖∑ x, f e x * d i (x, y)‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ (⟨σ, k⟩:E))
  · have rel : Obj.Res (Raw.of L (w t k)).obj
        (Raw.of M (act (d i) (w t k))).obj :=
      Obj.res_obj.mpr ((Layout.res_iff L M _ _).mpr
        ⟨_, (h i).1.hom (Int.castRingHom K), fun _ => rfl⟩)
    exact stable _ _ _ rel ((g t k).2 (rel.ne hn)) hn

private theorem liquid_power [Fintype S] [Nonempty X]
    (res : L.Res v M z) :
    ∃ d, ∀ (n : ℕ) (a b : ℝ) (W : WeightTest K S),
      0 ≤ b →
      (∀ r s j, Obj.Res r s → W r j → s ≠ 0 → W s j) →
      LocalExpansion (L.pow n) (tpow v n) a b W →
      HasSpanBound ((Raw.of M z).obj ^ n)
        (a + (bits (K →+* ℂ) + b)) (b + charge d n) W := by
  obtain ⟨m, hm, hz⟩ := (Layout.res_iff _ _ _ _).mp res
  refine ⟨Fintype.card (X × Y) + Fintype.card X * Fintype.card S,
    fun n a b W hb stable h => ?_⟩
  rw [←Raw.power_obj]
  refine liquid_of_tintable (M:=M.pow n) (z:=tpow z n) h stable hb (charge_nonneg ..) ?_
  intro E tE f
  obtain ⟨B, tB, hB, p, d, e, pure⟩ := benign_power hm n f
  refine ⟨B, tB, by rw [two_charge]; exact_mod_cast hB, p, d, fun y => ?_, pure⟩
  rw [tpow_apply]
  simp_rw [hz, Fintype.prod_sum, Finset.prod_mul_distrib, e, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold act
  simp_rw [Finset.mul_sum, tpow_apply]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm ..

/-! ### Bonds and their liquidity -/

universe u

variable {I : Type u}

namespace PowerBound

variable {P : WeightedPrices K S I} {x y : Obj K S} {a a' : ℝ} {b b' : I → ℝ}

lemma mono (h : PowerBound P x a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    PowerBound P x a' b' := by
  intro hx
  obtain ⟨X, tX, L, v, rel, d, g⟩ := h hx
  exact ⟨X, tX, L, v, rel, d, fun n => (g n).mono
    (by gcongr) le_rfl (fun _ _ h i => (h i).trans
      (mul_le_mul_of_nonneg_left (hb _) (Nat.cast_nonneg _)))⟩

lemma res (h : PowerBound P x a b) (rel : x.Res y) :
    PowerBound P y a b := by
  intro hy
  obtain ⟨X, tX, L, v, r, g⟩ := h (rel.ne hy)
  exact ⟨X, tX, L, v, r.trans rel, g⟩

private theorem via_obj {α β}
    (eq : (Raw.of L v).obj = (Raw.of M z).obj)
    (ne : (Raw.of L v).obj ≠ 0)
    (h : LocalExpansion M z α β W) : LocalExpansion L v α β W := by
  obtain ⟨e, he, eq⟩ := Raw.iso_of eq ne
  rw [show v = z ∘ e from funext eq]
  exact h.comap e he

lemma mul (hx : PowerBound P x a b) (hy : PowerBound P y a' b') :
    PowerBound P (x*y) (a+a') (fun i => b i + b' i) := by
  intro hn
  obtain ⟨X, tX, L, v, r, c, g⟩ := hx (left_ne_zero_of_mul hn)
  obtain ⟨Y, tY, M, z, s, d, h⟩ := hy (right_ne_zero_of_mul hn)
  refine ⟨X × Y, inferInstance, L.prod M, tmul v z, r.mul s, c+d, fun n => ?_⟩
  rw [charge_add, mul_add]
  refine via_obj ?_ ?_ ((g n).prod (h n) ?_)
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj =
      ((Raw.of L v).power n).obj * ((Raw.of M z).power n).obj
    rw [Raw.power_obj, Raw.power_obj, Raw.power_obj, Raw.prod_obj, mul_pow]
  · change ((((Raw.of L v).prod (Raw.of M z)).power n)).obj ≠ 0
    rw [Raw.power_obj, Raw.prod_obj]
    exact pow_ne_zero _ ((r.mul s).ne hn)
  · intro x j y k hx hy _ i
    rw [Int.cast_add]
    linarith only [hx i, hy i, (P.price i).mul_le x y]

lemma of_fits (hv : IntegralEntries v) (g : ∀ t, LocalBound t v a) :
    PowerBound P (Raw.of L v).obj a (fun i => P.price i (Raw.of L v).obj) := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, 0, fun n => ?_⟩
  rw [charge, Nat.cast_zero, zero_mul]
  refine LocalExpansion.trivial (hv.pow _) (fun t => (g t).pow _) ?_
  intro i
  rw [Int.cast_zero, mul_zero, add_zero]
  change P.price i ((Raw.of L v).power n).obj ≤ _
  rw [Raw.power_obj, (P.price i).pow]

lemma one : PowerBound P (1 : Obj K S) 0 (fun _ => 0) := by
  refine (of_fits (L:=(Raw.one K S).lay) (v:=(Raw.one K S).val)
    (fun _ => isIntegral_one) (fun _ => LocalBound.unit _)).mono le_rfl fun i => ?_
  exact (P.price i).one.le

lemma prod {J : Type*} (t : Finset J) (x : J → Obj K S) (a : J → ℝ) (b : J → I → ℝ)
    (h : ∀ j ∈ t, PowerBound P (x j) (a j) (b j)) :
    PowerBound P (∏ j ∈ t, x j) (∑ j ∈ t, a j) (fun i => ∑ j ∈ t, b j i) := by
  induction t using Finset.induction_on with
  | empty => simpa using (one (P:=P))
  | insert j t hj ih =>
    simp only [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).mul
      (ih fun _ hk => h _ (Finset.mem_insert_of_mem hk))

/-- Crude bound on a fixed object after arbitrary site relabeling. -/
theorem crude (x : Obj K S) :
    ∃ a, ∀ {T : Type} {J : Type u} (P : WeightedPrices K T J) (f : S → T),
      PowerBound P (Obj.map f x) a (fun i => P.price i (Obj.map f x)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨z, hz, h⟩ := clear r.val
  obtain ⟨a, ha⟩ := h.fits
  refine ⟨a, fun {T J} P f => ?_⟩
  let L := r.lay.map f
  let x := (Raw.of L r.val).obj
  let y := (Raw.of L (z • r.val)).obj
  have rel : x.Res y := by
    apply Obj.res_obj.mpr
    rw [show z • r.val = (fun i => r.val i * z) from funext fun _ => mul_comm ..]
    exact Layout.res_mul _ (L.pure_const _)
  have inv : y.Res x := by
    apply Obj.res_obj.mpr
    change L.Res (z • r.val) L r.val
    have eq : (fun i => (z • r.val) i * z⁻¹) = r.val := funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_right_comm, mul_inv_cancel₀ hz, one_mul]
    simpa only [eq] using Layout.res_mul (z • r.val) (L.pure_const z⁻¹)
  exact (((of_fits (L:=L) h ha).res inv).mono le_rfl fun i => (P.price i).res rel)

private theorem liquidity_core [Fintype S] (h : PowerBound P x a b) (hx : x ≠ 0) :
    ∃ d, ∀ n : ℕ,
      let e := bits (K →+* ℂ) + charge d n
      HasSpanBound (x^n) (n*a + e) e (P.within (fun i => n * b i)) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  let := Fintype.ofFinite r.X
  obtain ⟨X, tX, L, v, rel, c, g⟩ := h hx
  have : Nonempty X := ⟨(Raw.exists_ne (rel.ne hx)).choose⟩
  obtain ⟨d, p⟩ := liquid_power (Obj.res_obj.mp rel)
  refine ⟨c+d, fun n => ?_⟩
  dsimp only
  rw [charge_add]
  have transfer : ∀ r s j, Obj.Res r s → P.within (fun i => n * b i) r j →
      s ≠ 0 → P.within (fun i => n * b i) s j :=
    fun _ _ _ rs hr _ i => (add_le_add_left ((P.price i).res rs) _).trans (hr i)
  refine (p n _ _ _ (charge_nonneg ..) transfer (g n)).mono
    ?_ (le_add_of_nonneg_left (bits_nonneg _)) (fun _ _ => id)
  linarith only [charge_nonneg d n]

lemma liquid [Finite S] (h : PowerBound P x a b) :
    ∃ e, HasSpanBound x (a+e) e (P.within b) := by
  by_cases hx : x = 0
  · rw [hx]
    exact ⟨0, HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  exact ⟨bits (K →+* ℂ) + charge d 1, by simpa using g 1⟩

open Filter in
lemma liquid_pow [Finite S] (h : PowerBound P x a b) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧
      HasSpanBound (x^n) (n*a + ε*n) (ε*n) (P.within (fun i => n * b i)) := by
  by_cases hx : x = 0
  · exact ⟨1, by decide, by rw [hx, pow_one]; exact HasSpanBound.zero⟩
  let := Fintype.ofFinite S
  obtain ⟨d, g⟩ := h.liquidity_core hx
  have big := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (bits (K →+* ℂ) / (ε/2)))
  obtain ⟨n, np, hn, cn⟩ := ((eventually_gt_atTop 0).and
    (big.and (eventually_charge_le d (half_pos he)))).exists
  have le : bits (K →+* ℂ) + charge d n ≤ ε*n := by
    linarith only [(div_le_iff₀ (half_pos he)).mp hn, cn]
  exact ⟨n, np, (g n).mono (by gcongr) le (fun _ _ => id)⟩

end PowerBound

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Weights
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grouping words and restricting to nonnegative weights
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical
open Filter Multiplicative

set_option maxHeartbeats 50000

variable {K S : Type} [Field K] {I : Type*}

variable [NumberField K]

private lemma batch (P : WeightedPrices K S I) (b : I → ℝ) (a δ : ℝ) :
    Batch (Cashable P b a δ) where
  mono h hs le := by
    unfold Cashable at *
    exact h.mono (by gcongr) (by gcongr)
      (fun _ _ hx => Submonoid.closure_mono (Set.inter_subset_inter_left _ hs) hx)
  one := by
    simp only [Cashable, Prod.snd_one, Prod.fst_one, toAdd_one, Nat.cast_zero,
      zero_mul, add_zero]
    exact HasSpanBound.one (Submonoid.one_mem _)
  mul hx hy := by
    simp only [Cashable, Prod.snd_mul, Prod.fst_mul, toAdd_mul, Nat.cast_add,
      add_mul] at *
    rw [add_add_add_comm (_*δ), add_add_add_comm (_*a)]
    exact hx.mul hy (fun _ _ _ _ hr hs _ => Submonoid.mul_mem _ hr hs)

variable {P : WeightedPrices K S I} {b : I → ℝ} {a δ : ℝ}

private lemma cash {n : ℕ} {x : Obj K S} {e c : ℝ}
    (hn : 0 < n)
    (h : HasSpanBound x (n*a + e) e (P.within (fun i => n * b i)))
    (le : e ≤ n*δ + c) :
    ∃ s, s.Finite ∧ Cashable P b a δ (ofAdd n, x) s c := by
  have key : ∀ᶠ s : Finset (GradedTensor K S) in atTop,
      HasSpanBound x (n*a + e) e (issues (reserve P b s) n) := by
    apply h.finite_mono
    intro y j _ hy
    filter_upwards [eventually_finset_mem_atTop (issue n y j)] with s hs
    exact Submonoid.subset_closure ⟨hs, hy, fun z => (hn.ne' z).elim⟩
  obtain ⟨s, hs⟩ := key.exists
  exact ⟨s, s.finite_toSet, hs.mono (add_le_add_right le _) le (fun _ _ => id)⟩

/-- Uniform inventory funding words at the stated liquidity, up to
a per-unit charge δ and a constant charge. -/
theorem stock [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (hd : 0 < δ) :
    ∃ M : Submonoid (GradedTensor K S), M.FG ∧ M ≤ P.bank b ∧
      ∃ c : ℝ, ∀ n, ∀ x ∈ Words A n,
        HasSpanBound x (n*a + (n*δ+c)) (n*δ+c) (issues M n) := by
  refine (fun H => ?_) ((batch P b a δ).uniformly
    (Alpha.generators_finite hf) ?_ ?_)
  · obtain ⟨s, fs, c, g⟩ := H
    refine ⟨reserve P b s, ?_,
      Submonoid.closure_le.mpr Set.inter_subset_right,
      c, fun n x hx => g (ofAdd n, x) (words_iff.mp hx)⟩
    have f := fs.inter_of_left (P.bank b)
    exact ⟨f.toFinset, by rw [f.coe_toFinset]; rfl⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    obtain ⟨c, h⟩ := (hb n x hx).liquid
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=c) hn h
      (le_add_of_nonneg_left (by positivity))
    exact ⟨s, fs, c, g⟩
  · rintro _ ⟨⟨n,x⟩, ⟨hx, hn⟩, rfl⟩
    change 0 < n at hn
    obtain ⟨m, hm, h⟩ := (hb n x hx).liquid_pow
      (by positivity : (0:ℝ) < n*δ)
    simp only [← mul_assoc (m:ℝ), ← Nat.cast_mul] at h
    obtain ⟨s, fs, g⟩ := cash (δ:=δ) (c:=0) (Nat.mul_pos hm hn) h
      (by rw [Nat.cast_mul, add_zero]; exact le_of_eq (by ring))
    refine ⟨s, fs, m, hm, ?_⟩
    have eq : (ofAdd n, x)^m = (ofAdd (m*n), x^m) :=
      Prod.ext (ofAdd_nsmul m n).symm rfl
    rw [eq]
    exact g

omit [NumberField K] in
/-- Nonnegative-weight payouts from the stock have a uniform finite
alphabet at the target prices. -/
theorem withdraw {M : Submonoid (GradedTensor K S)}
    (fg : M.FG) (ok : M ≤ P.bank b) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ n x j, issues M n x j → 0 ≤ j → x ∈ Words B n := by
  let w : GradedTensor K S →* _ := MonoidHom.snd _ _
  obtain ⟨s, hs⟩ := fg_cut w fg
  let B : Alpha K S := (fun t => (toAdd t.1.1, t.1.2)) '' (s : Set (GradedTensor K S))
  have good (t) (ht : t ∈ (s : Set (GradedTensor K S))) :
      t ∈ P.bank b ∧ 0 ≤ toAdd t.2 := by
    have h : t ∈ cut w M := by rw [← hs]; exact Submonoid.subset_closure ht
    exact ⟨ok h.1, h.2⟩
  refine ⟨B, s.finite_toSet.image _, ?_, ?_⟩
  · rintro n x ⟨t, ht, e⟩ i
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨⟨h, _⟩, pos⟩ := good t ht
    refine le_trans ?_ (h i)
    exact le_add_of_nonneg_right (mul_nonneg (P.nonneg _) (by exact_mod_cast pos))
  · have all (t) (ht : t ∈ cut w M) : t.1.2 ∈ Words B (toAdd t.1.1) := by
      rw [← hs] at ht
      induction ht using Submonoid.closure_induction with
      | mem t ht =>
        rcases Nat.eq_zero_or_pos (toAdd t.1.1) with hz | hp
        · rw [(good t ht).1.2 hz, hz]; exact word_one
        · exact word_single ⟨t, ht, rfl⟩ hp
      | one => exact word_one
      | mul _ _ _ _ h k => exact word_mul h k
    exact fun n x j h hj => all (issue n x j) ⟨h,hj⟩

/-- Cash a funded ticket using a single finite alphabet (uniform as
power varies), with small overhead rate. -/
theorem redeem [Finite S] {A : Alpha K S} (hf : A.Finite)
    (hb : ∀ n x, (n,x) ∈ A → PowerBound P x (n*a) (fun i => n * b i))
    (r : Raw K S) {c ε : ℝ} (hc : 0 < c) (he : 0 < ε)
    (room : a + ε/2 + c + 2 * bits r.X ≤ 0) :
    ∃ B : Alpha K S, B.Finite ∧
      (∀ n x, (n,x) ∈ B → ∀ i, P.price i x ≤ n * b i) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A n) (c*n) (ε/2*n) (r.obj ^ n) →
        DualBound (Words B n) (c*n) (ε*n) (r.obj ^ n) := by
  have hd : 0 < ε/8 := by positivity
  obtain ⟨M, fg, ok, d, stock⟩ := stock hf hb hd
  obtain ⟨B, fb, cheap, bank⟩ := withdraw fg ok
  refine ⟨B, fb, cheap, ?_⟩
  have large (x : ℝ) : ∀ᶠ n : ℕ in atTop, x < n*(ε/8) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually (eventually_gt_atTop _)
  filter_upwards [large (-d), large (d + bits (LocalIndex K))] with n h1 h2
  let := Fintype.ofFinite r.X
  rw [← r.power_obj]
  intro t
  apply Tests.ticket (L := r.lay.pow n) (t := tpow r.val n)
  rw [show ε*n = ε/2*n + ε/2*n by ring]
  refine (t _ _ _ rfl).trans (fun w hw => ?_)
  have g := stock n _ hw (r.lay.pow n) w rfl
  refine (g.exit (by linarith only [h1])
    (mul_nonneg hc.le (Nat.cast_nonneg n)) ?_
    (fun y j hy _ hj => bank n y j hy hj)).mono
    Set.Subset.rfl le_rfl ?_
  · rw [bits_fun, Nat.card_fin]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) room,
      h2, bits_nonneg (LocalIndex K)]
  · linarith only [h2, bits_nonneg (LocalIndex K)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_UniformBounds
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Uniform bounds for powers of a family of tensors
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S T : Type} [Field K] [NumberField K] {I : Type*}

open Filter
open scoped Pointwise

namespace UniformBound

variable {P : WeightedPrices K S I} {U V : Set (Obj K S)}
variable {a a' : ℝ} {b b' : I → ℝ}

lemma singleton {x : Obj K S} (h : PowerBound P x a b) : UniformBound P {x} a b := by
  rintro _ rfl
  exact h

lemma mono (h : UniformBound P U a b) (ha : a ≤ a') (hb : ∀ i, b i ≤ b' i) :
    UniformBound P U a' b' :=
  fun _ hx => (h _ hx).mono ha hb

lemma mul (h : UniformBound P U a b) (k : UniformBound P V a' b') :
    UniformBound P (U*V) (a+a') (fun i => b i + b' i) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact (h _ hx).mul (k _ hy)

lemma pow (h : UniformBound P U a b) (n : ℕ) :
    UniformBound P (U^n) (n*a) (fun i => n * b i) := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact singleton PowerBound.one
  | succ n ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

private lemma pad {x : Obj K S} {J : ℕ}
    (hj : 0 < J) (h : UniformBound P U (J*a) (fun i => J * b i))
    (buy : AsymptoticSpan (x^J) U) (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ A : Alpha K S, A.Finite ∧
      (∀ n y, (n,y) ∈ A → PowerBound P y (n*a) (fun i => n * b i)) ∧
      ∀ᶠ n in atTop,
        DualBound (Words A (J*n)) (c*(J*n : ℕ)) (ε*(J*n : ℕ)) (x^(J*n)) := by
  obtain ⟨B, fb, hb, yes⟩ := buy (c*J) (ε*J) (by positivity)
  refine ⟨TensorPrice.pad J B, fb.image _, ?_, yes.mono ?_⟩
  · rintro n y ⟨⟨m,z⟩, hz, e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨w, hw, rel⟩ := hb hz
    simp only [Nat.mul_comm J, Nat.cast_mul, mul_assoc]
    exact (h.pow m w hw).res rel
  · intro n t
    rw [pow_mul, Nat.cast_mul, ← mul_assoc, ← mul_assoc ε]
    exact t.mono (words_pad hj) le_rfl le_rfl

end UniformBound

/-- ThermalSystem principle. It suffices to finance a purchase with
sufficiently negative mass per unit. In that financing we may
add hidden sites and choose extensions and slopes.

We ask that all powers of the requested menu be finite; this is
automatic if the menu is finite. -/
theorem engine [Laws] [Finite S] [Nonempty S]
    (x : Obj K S) (V : Set (Obj K S)) (b : Price K S → ℝ)
    (live : Live V) (finite : ∀ n : ℕ, (V^n).Finite)
    (budget : ∀ i, ∃ y ∈ V, b i ≤ i y)
    (finance : ∀ a : ℝ,
      ∃ (J : ℕ) (_ : 0 < J),
      ∃ (T : Type) (_ : Finite T) (f : S → T) (_ : Function.Injective f),
      ∃ (P : WeightedPrices K T (Price K S)) (_ : ∀ i, (P.price i).pull f = i),
      ∃ (U : Set (Obj K T)), UniformBound P U (J*a) (fun i => J * b i) ∧
        AsymptoticSpan ((Obj.map f x)^J) U) :
    AsymptoticSpan x V := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  apply Laws.splice _ _ live
  intro c hc ε he
  let a := -(ε/2 + c + 2 * bits r.X)
  obtain ⟨J, hj, T, _, f, hf, P, ext, U, fund, buy⟩ := finance a
  obtain ⟨g, hg⟩ := hf.hasLeftInverse
  obtain ⟨A, fa, hb, tickets⟩ := UniformBound.pad hj fund buy c (half_pos he)
  have room : a + ε/2 + c + 2 * bits r.X ≤ 0 := by unfold a; linarith only
  obtain ⟨B, fb, cheap, upgrade⟩ := redeem fa hb (r.map f) hc he room
  refine ⟨J, hj, B.pre f, Alpha.finite_pre fb hg, fun m y hy _ => ?_, ?_⟩
  · refine buy_of_prices _ _ (finite m) (live.pow m) (fun i => ?_)
    obtain ⟨z, hz, low⟩ := budget i
    have hi : i y ≤ m * b i :=
      (congrArg (fun q : Price K S => q y) (ext i)).symm.trans_le
        (cheap m (Obj.map f y) hy i)
    exact ⟨z^m, Set.pow_mem_pow hz, hi.trans (by rw [i.pow]; gcongr)⟩
  · have tend : Tendsto (J * ·) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hj) tendsto_id
    filter_upwards [tickets, tend.eventually upgrade] with n t u
    apply DualBound.word_unmap hg
    rw [map_pow]
    exact u t

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Comparison
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.Cube.boxPointNonempty _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Asymptotic order from price comparisons after arbitrary site maps
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Pointwise Classical

set_option maxHeartbeats 50000

variable {K S : Type} [Field K] [NumberField K]

universe u

/-- Crude finance of a menu, with no discount. -/
theorem crude (d : Menu K S) :
    ∃ a, ∀ {T} {I : Type u} (P : WeightedPrices K T I) (i : S → T),
      UniformBound P (Menu.map i d) a (fun p => ((P.price p).pull i).pay d) := by
  choose mass h using fun x : d => PowerBound.crude.{u} x.val
  obtain ⟨y, hy⟩ := Finite.exists_max mass
  refine ⟨mass y, fun P i => ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (h ⟨x,hx⟩ P i).mono (hy _) (fun p => ((P.price p).pull i).le_pay hx)

namespace Finance

variable {D Y : Menu K S}

lemma pow (h : Finance D Y) {n : ℕ} (hn : 0 < n) :
    Finance (D^n) (Y^n) := by
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a/n)
  refine ⟨J, hj, T, ft, i, hi, P, ext, U^n, (fund.pow n).mono ?_ ?_, fun q => ?_⟩
  · rw [mul_left_comm, mul_div_cancel₀ _ (by positivity)]
  · intro p
    dsimp only
    rw [mul_left_comm, p.pay_pow]
  · dsimp only
    rw [Price.pay_pow, q.pay_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (low q) (Nat.cast_nonneg _)

lemma credit (s : Menu K S)
    (h : PriceComparison (fun p => p.pay D - p.pay s) (fun p => p.pay Y - p.pay s)) :
    Finance D Y := by
  obtain ⟨b, crude⟩ := crude.{1} s
  intro a
  obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h (a-b)
  refine ⟨J, hj, T, ft, i, hi, P, ext, (Menu.map i s)^J * U,
    (((crude P i).pow J).mul fund).mono (by linarith only) ?_, fun q => ?_⟩
  · intro p
    rw [ext]
    linarith only
  · rw [q.pay_mul, q.pay_pow, ← q.pay_pull]
    linarith only [low q]

lemma spectator (h : Finance D Y) (s : Menu K S) :
    Finance (s*D) (s*Y) := by
  apply credit s
  simpa only [Finance, Price.pay_mul, add_sub_cancel_left] using h

variable [Laws]

lemma buy [Finite S] [Nonempty S] (h : Finance D Y)
    {x z : Obj K S} (hx : x ∈ D) (rel : x.Res z) :
    AsymptoticSpan z Y := by
  apply engine z Y (fun p => p.pay Y) Y.live (Menu.finite_pow Y.finite)
  · intro p
    obtain ⟨y, hy, _, eq⟩ := p.pay_achieve Y
    exact ⟨y, hy, eq.le⟩
  · intro a
    obtain ⟨J, hj, T, ft, i, hi, P, ext, U, fund, low⟩ := h a
    have : Nonempty T := Nonempty.map i inferInstance
    refine ⟨J, hj, T, ft, i, hi, P, ext, U, fund,
      buy_of_prices _ _ U.finite U.live (fun q => ?_)⟩
    obtain ⟨y, hy, _, eq⟩ := q.pay_achieve U
    refine ⟨y, hy, le_trans ?_ ((low q).trans eq.le)⟩
    rw [q.pow, ← q.pull_apply]
    exact mul_le_mul_of_nonneg_left (((q.pull i).res rel).trans
      ((q.pull i).le_pay hx)) (Nat.cast_nonneg _)

lemma tx (h : ∀ {T} [Finite T] [Nonempty T] (f : S → T),
    Finance (Menu.map f D) (Menu.map f Y)) :
    AsymptoticOrder (D : Set (Obj K S)) Y := by
  intro T ft nt f m x hx s z rel
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [pow_zero] at hx ⊢
    exact AsymptoticSpan.res ⟨_, Set.mul_mem_mul (Set.mem_singleton _) hx, rel⟩
  by_cases hz : z = 0
  · rw [hz]
    exact AsymptoticSpan.zero _
  have hs := left_ne_zero_of_mul (rel.ne hz)
  exact (((h f).pow pos).spectator (Menu.single s hs)).buy
    (Menu.mul_mem (Menu.mem_single hs |>.mpr rfl) hx) rel

end Finance

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Expansion
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tile expansion

A bond criterion by splitting per column with two weights.
Products give an expansion indexed by words for each power; we
compress by their histograms, as in `Tensor/Price/Sums` (compare
also `splitPower` usage in `Tensor/Flat/Laws`).
Price width and one bit of column bound per factor pay for the
summation along each fiber; weights are consistent by histogram.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [Fintype X] [Fintype Y]

variable {t : LocalIndex K}

lemma LocalBound.sum [CharZero K] {v : Y → X → K} {a : ℝ}
    (h : ∀ y, LocalBound t (v y) a) :
    LocalBound t (∑ y, v y) (a + bits Y) := by
  cases t with
  | none =>
    intro x
    rw [Finset.sum_apply]
    exact (DyadicBound.sum _ _ (fun y _ => h y x)).mono
      (le_add_of_nonneg_right (bits_nonneg _))
  | some σ =>
    have entry (x : X) :
        ‖σ ((∑ y, v y) x)‖ ^ 2 ≤ 2 ^ bits Y * ∑ y, ‖σ (v y x)‖ ^ 2 := by
      rw [Finset.sum_apply, map_sum]
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1:ℝ))
        (fun y => ‖σ (v y x)‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at cs
      exact cs.trans (mul_le_mul_of_nonneg_right (card_le_rpow_bits Y) (by positivity))
    refine (Finset.sum_le_sum (fun x _ => entry x)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun y _ => (show ∑ x, ‖σ (v y x)‖ ^ 2 ≤ _ from h y)))
      (by positivity)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm, two_add,
      mul_pow, pow_two ((2:ℝ)^bits Y), mul_assoc]
    gcongr
    exact card_le_rpow_bits _

lemma DyadicBound.prod [CharZero K] {I : Type*} (s : Finset I)
    (a : I → ℝ) (v : I → K) (h : ∀ i, DyadicBound (a i) (v i)) :
    DyadicBound (∑ i ∈ s, a i) (∏ i ∈ s, v i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; exact .of_int isIntegral_one
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i).mul ih

lemma LocalBound.pi [CharZero K] [DecidableEq Y] {v : Y → X → K} {a : Y → ℝ}
    (h : ∀ y, LocalBound t (v y) (a y)) :
    LocalBound t (tpi v) (∑ y, a y) := by
  cases t with
  | none => exact fun x => .prod _ _ _ (fun y => h y _)
  | some σ =>
    simp only [LocalBound, tpi_apply, map_prod, norm_prod,
      Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2), ← Finset.prod_pow]
    rw [← Fintype.prod_sum (fun y x => ‖σ (v y x)‖ ^ 2)]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun y _ => h y)

variable {p : Price K S} {x : Obj K S} {b b' : ℝ}
  {I : Type} [Finite I] {L : Layout S X} {g : I → S}

lemma AtMost.mono (h : AtMost p x b) (le : b ≤ b') : AtMost p x b' :=
  fun hx => (h hx).trans le

lemma AtMost.prod {x : Y → Obj K S} {b : Y → ℝ} (h : ∀ i, AtMost p (x i) (b i)) :
    AtMost p (∏ i, x i) (∑ i, b i) := by
  intro hn
  exact (p.prod_le _ _).trans
    (Finset.sum_le_sum fun i hi => h i (Finset.prod_ne_zero_iff.mp hn i hi))

lemma AtMost.pi {n : ℕ} {v : Fin n → X → K} {b : Fin n → ℝ}
    (h : ∀ i, AtMost p (Raw.of L (v i)).obj (b i)) :
    AtMost p (Raw.of (L.pow n) (tpi v)).obj (∑ i, b i) := by
  change AtMost p (Raw.pi (fun i => Raw.of L (v i))).obj _
  rw [Raw.pi_obj]
  exact prod h

variable [Laws]

lemma AtMost.sum (hg : L.supp ⊆ Set.range g)
    {v : Y → X → K} (h : ∀ i, AtMost p (Raw.of L (v i)).obj b) :
    AtMost p (Raw.of L (∑ i, v i)).obj (b + p.width g * bits Y) := by
  intro hn
  obtain ⟨i, hi⟩ : ∃ i, (Raw.of L (v i)).obj ≠ 0 := by
    by_contra! he
    exact hn (Raw.obj_zero.mpr (Finset.sum_eq_zero fun i _ => Raw.obj_zero.mp (he i)))
  have : Nonempty Y := ⟨i⟩
  obtain ⟨j, hj⟩ := Laws.summation p L v g hg
  refine hj.trans (add_le_add_left ?_ _)
  by_cases e : (Raw.of L (v j)).obj = 0
  · rw [e, p.zero]
    exact (p.nonneg _).trans (h i hi)
  · exact h j e

omit [Laws] in
private lemma tally [DecidableEq Y] {n : ℕ} (f : Fin n → Y) (j : Y → ℤ) :
    ∑ i, j (f i) = ∑ y, ((wordType f y).val : ℤ) * j y := by
  rw [← Fintype.sum_fiberwise f]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only [wordType]
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_congr rfl fun i _ => congrArg j i.property

omit [Laws] in
private lemma fiber_le {n : ℕ} (a : Bool → Fin (n+1)) :
    bits {f // wordType f = a} ≤ n := by
  rcases isEmpty_or_nonempty {f // wordType f = a} with he | ⟨⟨f, rfl⟩⟩
  · simp [bits]
  · simpa using bits_wordType_fiber f (fun _ => 1)
      (by rw [Fintype.sum_bool, Real.rpow_neg_one]; norm_num)

/-- Criterion for getting a bond from binary splittings. The hypothesis
budgets for one bit of summation (width on the pricing side, one on the
size side) per copy. -/
theorem PowerBound.binary [NumberField K]
    {D : Type*} {P : WeightedPrices K S D} {v : X → K} {u : LocalIndex K → ℝ}
    {a : ℝ} {b : D → ℝ}
    (hv : IntegralEntries v) (hg : L.supp ⊆ Set.range g) (hu : tax u ≤ a)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        ∀ k, AtMost (P.price k) (Raw.of L (w i)).obj
          (b k - (P.price k).width g - P.slope k * j i)) :
    PowerBound P (Raw.of L v).obj a b := by
  intro _
  refine ⟨X, inferInstance, L, v, .refl _, Fintype.card Bool, fun n =>
    ⟨hv.pow n, (fun t => n * u t), by rw [tax_scale]; gcongr, fun t => ?_⟩⟩
  obtain ⟨w, j, eq, e⟩ := split t
  let T := Bool → Fin (n+1)
  let wt (r : T) : ℤ := ∑ i, ((r i).val : ℤ) * j i
  let word (f : Fin n → Bool) := tpi (fun i => w (f i))
  refine ⟨T, inferInstance, by rw [two_charge]; simp [T],
    (fun r => ∑ f : {f // wordType f = r}, word f.val), wt, fun x => ?_, fun r => ?_⟩
  · simp only [tpow_apply, eq, Finset.sum_apply]
    exact (Fintype.prod_sum (fun i k => w k (x i))).trans
      (Fintype.sum_fiberwise wordType (fun f => word f x)).symm
  let F := {f // wordType f = r}
  have wt_eq (f : F) : ∑ i, (j (f.val i) : ℝ) = (wt r : ℝ) := by
    rw [← Int.cast_sum, tally, f.property]
  have low : bits F ≤ _ := fiber_le r
  constructor
  · have each (f : F) : LocalBound t (word f.val) (n * (u t - 1) + wt r) := by
      simpa only [Finset.sum_add_distrib, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        using LocalBound.pi (fun i => (e (f.val i)).1)
    exact (LocalBound.sum each).mono (by linarith only [low])
  · intro hn k
    have each (f : F) : AtMost (P.price k) (Raw.of (L.pow n) (word f.val)).obj
        (n * (b k - (P.price k).width g) - P.slope k * wt r) := by
      simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, wt_eq f,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sub] using AtMost.pi (fun i => (e (f.val i)).2 k)
    have est := AtMost.sum ((L.supp_pow n).trans hg) each hn
    linarith only [est, mul_le_mul_of_nonneg_left low ((P.price k).width_nonneg g)]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Defect
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pull _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price defects from local approximations
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open scoped Classical

set_option maxHeartbeats 50000

variable {K S X Y : Type} [Field K] [NumberField K] [Fintype X] [Fintype Y]

variable [Laws] [Finite S] {p : Price K S} {L : Layout S X} {v : X → K}

private lemma discount_binary (hn : (Raw.of L v).obj ≠ 0)
    (hv : IntegralEntries v) {u : LocalIndex K → ℝ} (hu : tax u ≤ -1)
    {r : ℝ} (hr : 0 ≤ r)
    (split : ∀ t, ∃ (w : Bool → X → K) (j : Bool → ℤ),
      v = ∑ i, w i ∧
      ∀ i, LocalBound t (w i) (u t - 1 + j i) ∧
        AtMost p (Raw.of L (w i)).obj
          (p (Raw.of L v).obj - 20 - p.width id - r * j i)) :
    Nonempty (PriceDefect p) := by
  choose w j eq h using split
  let bit : Obj K S := (Raw.label K id (Fin 2)).obj
  let F := fun a : LocalIndex K × Bool => (Raw.of L (w a.1 a.2)).obj
  refine ⟨⟨_, hn, insert bit (Finset.univ.image F), _, hr, ?_⟩⟩
  intro T I f P scale err nn sl low
  have supp : (L.map f).supp ⊆ Set.range f := by
    rw [Layout.supp_map]
    exact Set.image_subset_range _ _
  refine PowerBound.binary hv supp hu (fun t => ⟨w t, j t, eq t, fun i =>
    ⟨(h t i).1, fun k live => ?_⟩⟩)
  have width : (P.price k).width f ≤ scale k * p.width id + err k := by
    refine ((P.price k).width_pull f id).symm.le.trans ?_
    exact low k bit (Finset.mem_insert_self ..)
  let x := (Raw.of L (w t i)).obj
  change Obj.map f x ≠ 0 at live
  have lx : x ≠ 0 := fun e => live (by rw [e, map_zero])
  apply (low k x (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨(t,i), Finset.mem_univ _, rfl⟩))).trans
  rw [sl]
  linarith only [width, mul_le_mul_of_nonneg_left ((h t i).2 lx) (nn k)]

omit [NumberField K] in
private lemma cost_other (e : X → K)
    (h : AtMost p (Raw.of L (v-e)).obj (p (Raw.of L v).obj)) :
    p (Raw.of L e).obj ≤ p (Raw.of L v).obj + p.width id := by
  have rel : Obj.Res (Raw.of L (v-e)).obj (Raw.of L (-(v-e))).obj := by
    apply Obj.res_obj.mpr
    rw [show -(v-e) = (fun i => (v-e) i * (-1)) from
      funext fun _ => (mul_neg_one _).symm]
    exact Layout.res_mul _ (L.pure_const _)
  calc
    _ = p (Raw.of L (v + -(v-e))).obj := by rw [← sub_eq_add_neg, sub_sub_cancel]
    _ ≤ _ := by
      refine (p.add_le L _ _ id (by simp)).trans
        (add_le_add_left (max_le le_rfl ((p.res rel).trans ?_)) _)
      by_cases n : (Raw.of L (v-e)).obj = 0
      · rw [n, p.zero]; exact p.nonneg _
      · exact h n

open Filter

omit [Laws] in
lemma eventually_large {c : ℝ} (hc : 0 < c) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ n * c := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (a / c))] with _ hn
  exact (div_le_iff₀ hc).mp hn

omit [Laws] in
private theorem fits_shift (hv : IntegralEntries v) (a : LocalIndex K → ℝ) :
    ∃ C : ℕ, (0:ℝ) < C ∧ ∀ t, LocalBound t v (a t + C) := by
  obtain ⟨b, hb⟩ := hv.fits
  obtain ⟨m, hm⟩ := (Set.finite_range (fun t => b - a t)).bddAbove
  obtain ⟨C, hc⟩ := exists_nat_gt (max m 0)
  exact ⟨C, (le_max_right ..).trans_lt hc, fun t => (hb t).mono
    (by have h : b - a t ≤ m := hm ⟨t,rfl⟩
        linarith only [h, (le_max_left ..).trans hc.le])⟩

/-- If a discount tile is impossible, the height obstruction holds. -/
theorem fence_of_no_discount (ng : PriceDefect p → False) : FiniteObstruction K S p := by
  intro X tX L v hn hv a ha δ hd fail
  obtain ⟨C, hc, fit⟩ := fits_shift hv a
  let r := δ/2 / C
  have hr : 0 < r := div_pos (half_pos hd) hc
  have rC : r * C = δ / 2 := div_mul_cancel₀ _ hc.ne'
  obtain ⟨M, hM⟩ := (eventually_large hr (20 + 2 * p.width id)).exists
  obtain ⟨n, choose, taxroom, room⟩ := (fail.and
    ((eventually_large (neg_pos.mpr ha) (M+3)).and
    (eventually_large (half_pos hd) (20 + p.width id)))).exists
  have block : (Raw.of (L.pow n) (tpow v n)).obj = (Raw.of L v).obj ^ n :=
    (Raw.of L v).power_obj n
  have live : (Raw.of (L.pow n) (tpow v n)).obj ≠ 0 :=
    block.symm ▸ pow_ne_zero n (mt Raw.obj_zero.mp hn)
  let u := fun t => n * a t + ((M:ℝ)+2)
  have hu : tax u ≤ -1 := by
    rw [tax_add, tax_const, tax_scale]
    linarith only [taxroom]
  apply ng
  apply Classical.choice
  refine discount_binary live (hv.pow n) hu hr.le ?_
  intro t
  obtain ⟨e, he, low⟩ := choose t
  refine ⟨(fun i => if i then tpow v n - e else e),
    (fun i => if i then n*C else -(M:ℤ)),
    by simp, ?_⟩
  intro i
  cases i with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_natCast]
    refine ⟨he.mono (by unfold u; linarith only), fun _ => ?_⟩
    have weak : AtMost p (Raw.of (L.pow n) (tpow v n - e)).obj
        (p (Raw.of (L.pow n) (tpow v n)).obj) := by
      refine low.mono ?_
      rw [block, p.pow]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ hd.le) (Nat.cast_nonneg _)
    exact (cost_other e weak).trans (by linarith only [hM])
  | true =>
    simp only [↓reduceIte, Int.cast_mul, Int.cast_natCast]
    refine ⟨?_, low.mono ?_⟩
    · rw [sub_eq_add_neg (tpow v n)]
      refine (((fit t).pow n).add (he.neg.mono ?_)).mono ?_
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hc.le)
          (Nat.cast_nonneg _)
      · unfold u
        linarith only [Nat.cast_nonneg (α:=ℝ) M]
    · rw [block, p.pow, mul_left_comm r, rC]
      linarith only [room]

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Amplification
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# No tile discount

The square estimates, the boundary coupons, and transaction
finance give a short-selling contradiction if there's a discount.
This proves the height obstruction on all finite sets of sites.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice Cube
open scoped Classical

set_option maxHeartbeats 50000

variable {K S B : Type} [Field K]

private lemma bond_sparse [NumberField K] (r : Raw K S)
    (ind : ∀ x, r.val x = 0 ∨ r.val x = 1) {n : ℕ}
    (sp : (Function.support r.val).ncard ≤ 2 ^ n)
    {I : Type*} (P : WeightedPrices K S I) :
    PowerBound P r.obj n (fun i => P.price i r.obj) := by
  let := Fintype.ofFinite r.X
  have solid : IntegralEntries r.val := by
    intro x
    rcases ind x with h | h
    · rw [h]; exact isIntegral_zero
    · rw [h]; exact isIntegral_one
  refine PowerBound.of_fits (L:=r.lay) solid ?_
  intro t
  cases t with
  | none =>
    exact fun x => (DyadicBound.of_int (solid x)).mono (by positivity)
  | some σ =>
    rw [Set.ncard_eq_toFinset_card] at sp
    let s := (Function.support r.val).toFinite.toFinset
    calc
      ∑ x, ‖σ (r.val x)‖ ^ 2
        = ∑ x ∈ s, ‖σ (r.val x)‖ ^ 2 := by
          refine (Finset.sum_subset (Finset.subset_univ s) ?_).symm
          intro x _ hx
          simp [s] at hx
          simp [hx]
      _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun x _ => by
        rcases ind x with h|h <;> simp [h])
      _ ≤ (2:ℝ) ^ (n:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Real.rpow_natCast]
        exact_mod_cast sp
      _ ≤ _ := by
        rw [sq]
        exact le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (by norm_num) (Nat.cast_nonneg _))

private lemma placed {d : Device K S B} {z : Obj K S} (hz : z ≠ 0) (i) :
    d.place i z ≠ 0 := by simpa [Device.place] using hz

private lemma grid_live (d : Device K S B) {z : Obj K S} (hz : z ≠ 0) :
    grid d z ≠ 0 :=
  mul_ne_zero d.live (Finset.prod_ne_zero_iff.mpr fun i _ => placed hz i)

private lemma grid_price (d : Device K S B) {z : Obj K S} (hz : z ≠ 0)
    (q : Price K (B ⊕ d.X)) :
    q (grid d z) = q d.scaffold.obj + ∑ i, q (d.place i z) := by
  have live := grid_live d hz
  unfold grid at *
  rw [q.mul d.live (right_ne_zero_of_mul live),
    q.prod _ _ (fun i _ => placed hz i)]

section Square
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {z : Obj K S} {L : Finset (Obj K S)} {d : Device K S w.B}
  {D C Y : Menu K w.B}

private lemma lower (h : Good w s z L d) (hz : z ≠ 0)
    (q : Price K (w.B ⊕ d.X))
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (q.pull Sum.inl)) :
    d.J * ((q.pull Sum.inl).pay D - (q.pull Sum.inl).pay C) ≤
      q (grid d z) := by
  rcases off with ⟨t, ht, mem, low, _⟩ | ⟨low, _⟩
  · have g := h.lower (q.scale t ht.le) mem
    rw [← grid_price d hz, q.scale_apply] at g
    apply (mul_le_mul_iff_right₀ ht).mp
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (by linarith only [low]) (Nat.cast_nonneg _)).trans g
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (sub_nonpos.mpr low)).trans (q.nonneg _)

private lemma rates {I : Type} [Fintype I] {N J : ℕ}
    (card : Fintype.card I = N*J) (npos : 0 < N)
    {t : ℝ} (ht : 0 < t)
    {e : I → ℝ} (he : (∑ i, e i) ≤ (N:ℝ)*J)
    (x : ℝ) :
    t * ∑ i, (t⁻¹ * (N:ℝ)⁻¹ * (x - 20) + 2 * (t⁻¹ * (N:ℝ)⁻¹ * e i)) ≤
      J * (x - 18) := by
  have np : (0:ℝ) < N := by positivity
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, card,
    nsmul_eq_mul, Nat.cast_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  calc
    _ ≤ t * ((N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
        2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J))) := by gcongr
    _ = _ := by
      rw [show (N:ℝ) * J * (t⁻¹ * (N:ℝ)⁻¹ * (x - 20)) +
          2 * (t⁻¹ * (N:ℝ)⁻¹ * (N*J)) =
          t⁻¹ * ((N:ℝ) * (N:ℝ)⁻¹ * (J * (x - 18))) by ring,
        mul_inv_cancel₀ np.ne', one_mul, mul_inv_cancel_left₀ ht.ne']

/-- Upper estimate / budget of an extending price.
Its pullback is tested on scaffold and placements.
The scale and error here are already in the units needed
for the tile discount lemma. -/
private lemma upper (h : Good w s z L d)
    [Finite B] (f : w.B → B) (p : Price K B)
    (off : BoundaryBound w.U (w.β + H.pull s z) w.C D C Y (p.pull f)) :
    ∃ (q' : Price K (B ⊕ d.X)) (scale : ℝ) (err : d.Tile → ℝ),
      q'.pull Sum.inl = p ∧ 0 ≤ scale ∧
      let q := q'.pull (Sum.map f id)
      (∀ i, ∀ x ∈ L, q (d.place i x) ≤ scale * H.pull s x + err i) ∧
      q d.scaffold.obj +
        ∑ i, (scale * (H.pull s z - 20) + 2 * err i) ≤
          d.J * ((p.pull f).pay Y - (p.pull f).pay C) := by
  have jp : (0:ℝ) ≤ d.J := Nat.cast_nonneg _
  rcases off with ⟨t, ht, mem, _, yield⟩ | ⟨_, yield⟩
  · obtain ⟨q', ext, sp, e, _, he, low⟩ := h.upper f (p.scale t ht.le) mem
    let q := q'.pull (Sum.map f id)
    refine ⟨q'.scale t⁻¹ (by positivity), t⁻¹ * (d.N:ℝ)⁻¹,
      (fun i => t⁻¹ * (d.N:ℝ)⁻¹ * e i), ?_, by positivity, ?_⟩
    · change (q'.pull Sum.inl).scale t⁻¹ (by positivity) = p
      rw [ext]
      ext
      rw [Price.scale_apply, Price.scale_apply, inv_mul_cancel_left₀ ht.ne']
    dsimp only
    constructor
    · intro i x hx
      change t⁻¹ * q (d.place i x) ≤ _
      rw [← mul_add, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((le_inv_mul_iff₀ (by exact_mod_cast d.Npos)).mpr (low i x hx))
        (by positivity)
    · change t⁻¹ * q d.scaffold.obj + _ ≤ _
      apply (mul_le_mul_iff_right₀ ht).mp
      rw [mul_add, mul_inv_cancel_left₀ ht.ne']
      refine (add_le_add sp (rates d.card d.Npos ht he _)).trans ?_
      rw [← mul_add, mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp
  · obtain ⟨q', ext, sp, low⟩ := h.rough f p
    refine ⟨q', 0, (fun _ => 0), ext, le_rfl, ?_⟩
    dsimp only
    refine ⟨fun i x _ => by rw [low, zero_mul, add_zero], ?_⟩
    simp only [zero_mul, mul_zero, add_zero, Finset.sum_const_zero]
    rw [Price.width_pull, Function.comp_id] at yield
    refine sp.trans ?_
    rw [mul_comm (w.C:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [yield]) jp

end Square

variable [NumberField K]
variable {H : Price K Plane} {w : Outline H} {s : S → Plane}
  {D C Y : Menu K w.B}

private lemma grid_finance (sale : PriceDefect (H.pull s))
    (supply : ∀ t : ℕ, ∃ d, t ≤ d.N ∧ Good w s sale.tile sale.tests d)
    (off : ∀ p, BoundaryBound w.U (w.β + H.pull s sale.tile) w.C D C Y p)
    [Finite B] (f : w.B → B) :
    Finance (Menu.map f D) (Menu.map f Y) := by
  apply Finance.credit (Menu.map f C)
  intro a
  obtain ⟨n, hn⟩ := exists_nat_gt ((w.C:ℝ) - a)
  obtain ⟨d, nd, h⟩ := supply n
  have ha : (w.C:ℝ) - d.N ≤ a :=
    sub_le_comm.mp (hn.le.trans (Nat.cast_le.mpr nd))
  let F := Sum.map f (id : d.X → d.X)
  choose q scale err ext nn track hi using
    fun p => upper h f p (off (p.pull f))
  let P : WeightedPrices K (B ⊕ d.X) (Price K B) :=
    ⟨q, (fun p => scale p * sale.slope),
      fun p => mul_nonneg (nn p) sale.nonneg⟩
  have live : Obj.map F (grid d sale.tile) ≠ 0 := by
    simpa using grid_live d sale.live
  refine ⟨d.J, d.Jpos, _, inferInstance, Sum.inl, Sum.inl_injective, P, ext,
    Menu.single _ live, UniformBound.singleton ?_, fun q' => ?_⟩
  · have tiles (i : d.Tile) :
        PowerBound P (Obj.map F (d.place i sale.tile)) (-1)
          (fun p => scale p * (H.pull s sale.tile - 20) + 2 * err p i) := by
      rw [Device.place, Obj.map_map]
      apply sale.bond _ P scale (fun p => err p i) nn (fun _ => rfl)
      intro p x hx
      rw [← Obj.map_map]
      exact track p i x hx
    have scaf : PowerBound P (Obj.map F d.scaffold.obj) ↑(w.C * d.J : ℕ)
        (fun p => (P.price p) (Obj.map F d.scaffold.obj)) :=
      bond_sparse (d.scaffold.map F) d.indicator h.sparse P
    rw [grid, map_mul, map_prod]
    refine (scaf.mul (PowerBound.prod _ _ _ _ (fun i _ => tiles i))).mono ?_ (fun p => ?_)
    · rw [Finset.sum_const, Finset.card_univ, d.card, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_mul]
      linarith only [mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d.J)]
    · dsimp only
      rw [← p.pay_pull, ← p.pay_pull]
      exact hi p
  · dsimp only
    rw [q'.pay_single, ← Price.pay_pull, ← Price.pay_pull]
    have eq : (q'.pull Sum.inl).pull f = (q'.pull F).pull Sum.inl := by
      rw [← q'.pull_comp, ← q'.pull_comp]
      rfl
    rw [eq]
    exact lower h sale.live (q'.pull F) (off _)

/-- The fence on all finite arrangements from a square price. -/
theorem fence_square [Laws] (H : Price K Plane) (metric : H.d = dist)
    (sq : Square H) [Finite S] [Nonempty S] (s : S → Plane) :
    FiniteObstruction K S (H.pull s) := by
  apply fence_of_no_discount
  intro sale
  obtain ⟨w, supply⟩ := sq s sale.tile sale.tests
  obtain ⟨a, b, unit⟩ := w.unit
  have one : (H.pull w.b).d a b = 1 := by rw [H.d_pull, metric, unit]
  obtain ⟨D, C, Y, gap, off⟩ := coupons _ one w.nhds
    (add_nonneg w.nonneg ((H.pull s).nonneg sale.tile)) w.C
  apply gap.not_ge
  apply Price.pay_tx
  apply Finance.tx
  intro T _ _ f
  exact grid_finance sale supply off f

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_ThermalPrice_Operator
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Euclidean and operator norm basics.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat
open Filter Topology
open scoped Classical Matrix

open scoped Matrix.Norms.L2Operator ComplexConjugate Kronecker
variable {I X Y Z W : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype W]

lemma eu_nonneg (x : X → ℂ) : 0 ≤ eu x := norm_nonneg _

@[simp] lemma eu_zero : eu (0 : X → ℂ) = 0 := norm_zero

@[simp] lemma eu_neg (x : X → ℂ) : eu (-x) = eu x := norm_neg (WithLp.toLp 2 x)

@[fun_prop] lemma continuous_eu : Continuous (eu (X := X)) := by unfold eu; fun_prop

lemma eu_sq (x : X → ℂ) : eu x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x)

@[simp]
lemma eu_single [DecidableEq X] (i : X) (c : ℂ) : eu (Pi.single i c : X → ℂ) = ‖c‖ := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (norm_nonneg _), eu_sq, Finset.sum_eq_single i] <;> simp +contextual

@[simp]
lemma eu_conj (x : X → ℂ) : eu (conj ∘ x) = eu x := by
  rw [← sq_eq_sq₀ (eu_nonneg _) (eu_nonneg _), eu_sq, eu_sq]; simp

end OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.atN_inj _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.mul_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.one_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.pow_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sample_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sup_atN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

variable {r s t : Raw S}

/-! ### Commutative monoid -/

/-! ### Bounds -/

variable {k l : ℕ}

variable {x y : Obj S}

/-! ### Allowed objects -/

variable {m : Mode}

/-! ### Wires -/

open Classical

namespace Raw

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_equiv [Finite Y] [Nonempty Y] (e : X ≃ Y) :
    (edge a b X).obj = (edge a b Y).obj := by
  refine obj_eq.mpr ⟨e.prodCongr e,
    fun _ _ _ h => ⟨fun g => congrArg e (h.1 g), fun g => congrArg e (h.2 g)⟩, ?_⟩
  intro p
  change wire X ℂ p = wire Y ℂ (e p.1, e p.2)
  simp [wire]

end Raw

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instCommMonoid _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instMul _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instOne _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instPartialOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSemilatticeSup _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.instSupDistrib _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.atN_inj _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.mul_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.one_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.pow_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sample_atN _root_.OAI.NumberTheory.Transcendence.Tensor.Tropical.Traj.sup_atN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-! ### Rounding pure tensors -/

/-! ### Simulations -/

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

namespace Sim

lemma expand (hr : r.Bounded k) (ha : 1 ∈ A) : Sim m A p k k r.lay r.val := by
  classical
  let := Fintype.ofFinite r.X
  let g (i x : r.X) : ℂ := (if x = i then 1 else 0) * r.val i
  refine ⟨r.X, inferInstance, g, hr.card, fun i => ?_, fun x => ?_⟩
  · have hg : r.lay.Pure (g i) :=
      (Layout.pure_eq r.lay.local_id (r.lay.local_const r.lay i)).mul (Layout.pure_const _ _)
    have hb (x) : ‖g i x‖ ≤ B k := by
      dsimp only [g]
      split
      · rw [one_mul]; exact hr.norm_le _
      · rw [zero_mul, norm_zero]; exact B_nn _
    refine ⟨Raw.one S, ha, (Realizes.local_mul
      (r.lay.local_const (Raw.one S).lay ()) hg hb).congr ?_⟩
    exact fun x => one_mul _
  · rw [show ∑ i, g i x = r.val x by simp [g]]
    exact Close.refl _

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

namespace Play

lemma mono (hs : Play m p h k A D) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Play m q e l A D :=
  fun _ hx => (hs _ hx).mono hp hh hk

end Play

open Filter

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma expand (hb : ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (n / d)) :
    Run m p d a (fun _ => 1) := by
  refine ⟨1, ?_⟩
  filter_upwards [hb] with n hn
  rw [one_mul]
  intro r hr
  exact (Sim.expand (hn _ hr) (Set.mem_one.mpr rfl)).mono le_rfl le_rfl (Nat.div_le_self ..)

end Run

lemma Run.sample (hs : Run m (p * (2 * k)) d a b) (hk : 0 < k) :
    Run m p d (fun n => a (n / k)) (fun n => b (n / k)) := by
  obtain ⟨u, hu⟩ := hs
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu, eventually_ge_atTop k] with n g hn
  have le := Nat.div_le_self n k
  refine g.mono ?_ (Nat.div_le_div_right le) (Nat.mul_le_mul_left u le)
  rw [mul_assoc, mul_assoc]
  apply Nat.mul_le_mul_left
  have := Nat.le_mul_of_pos_right k (Nat.div_pos hn hk)
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  omega

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

variable {S S' S'' : Type} {m : Mode}

variable {x y z : Traj S m}

lemma Tx.sample (h : Tx x y) {k : ℕ} (hk : 0 < k) :
    Tx (Traj.sample hk x) (Traj.sample hk y) :=
  fun _ d hd => (h _ d hd).sample hk

lemma Tx.konst (a : Obj S) (ha : a.Allowed m) : Tx (Traj.konst a ha) 1 := by
  intro p d hd
  obtain ⟨k, hk⟩ := a.exists_bounded
  exact Run.expand ((tendsto_divide hd).eventually (eventually_ge_atTop k) |>.mono (by
    intro n hn b hb
    rw [show b = a from hb]
    exact hk.mono hn))

lemma Tx.drop [Fintype S] [Nonempty S]
    (h : ∀ d : ℕ, 0 < d → ∃ z : Traj S m, Tx x (y * z) ∧
      ∀ᶠ n in atTop, ∀ a ∈ z.atN n, a.Bounded (n / d)) : Tx x y := by
  intro p d hd
  have hd' : 0 < d * 2 := by omega
  obtain ⟨z, htx, hb⟩ := h _ hd'
  rw [mul_comm] at htx
  refine (htx (p + 1) _ hd').compose (z * y).bound (fun q => ?_)
  simpa only [one_mul] using! (Run.expand (p := q) hb).mul _ y.allowed

/-! ### Individual objects and units -/

variable {a b : Obj S}

section Finite
variable [Fintype S] [Nonempty S]

/-! ### Root-stable comparison -/

theorem Stable.compare (hx : Stable x) (hy : Stable y)
    (hv : ∀ v, IsPrice Tx v → v x ≤ v y) : Tx x y := by
  let s := Classical.arbitrary S
  let a := (Raw.star s (Fin 2)).obj
  have ha : a.Allowed m := Raw.star_allowed _
  obtain ⟨k, hk⟩ := a.exists_bounded
  refine Tx.drop (fun d hd => ?_)
  let M := k * d + 1
  obtain ⟨j, hj, hr⟩ := tx_compatible.iterates (star_unit s) hv M
  have hpos : 0 < M * j := Nat.mul_pos (Nat.succ_pos _) hj
  have hs := hr.sample hpos
  rw [map_mul] at hs
  refine ⟨Traj.sample hpos (ray m a ^ j),
    (hx.entry hpos).trans (hs.trans (tx_compatible.mul_right _ (hy.exit hpos))),
    Eventually.of_forall (fun n => ?_)⟩
  rw [← ray_pow ha, Traj.sample_atN, ray_atN (ha.pow j)]
  intro b hb
  rw [Set.mem_singleton_iff.mp hb]
  refine ((hk.pow j).pow _).mono ((Nat.le_div_iff_mul_le hd).mpr ?_)
  rw [mul_right_comm, mul_right_comm k j d]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans
    (Nat.mul_div_le n (M * j))

/-! ### Price extensions -/

end Finite

variable {f : S → S'} {u w : Traj S' m}

/-! ### Baskets -/

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

/-! #### Stability -/

/-- Pack a larger budget from k copies of a smaller budget, plus fixed overhead.
We first cut to the k-fold budget and then divide each multiplicity by k. -/
lemma split_budget (k : ℕ) (hk : 0 < k) (r : ℝ) :
    ∃ z : Obj S, z.Allowed m ∧ ∀ c : ℝ, 0 ≤ c →
      ∀ x ∈ b.menu (k * c + r), ∃ y ∈ b.menu c ^ k, x ∣ y * z := by
  choose C hC using fun i => exists_nat_gt (r / b.weight i)
  let D i := C i + k
  refine ⟨_, b.pack_allowed D, ?_⟩
  rintro c hc x ⟨p, hp, rfl⟩
  let u i := p i - C i
  have hu : b.cost u ≤ k * c := by
    by_cases h : ∀ i, p i ≤ C i
    · rw [show u = 0 from funext (fun i => Nat.sub_eq_zero_of_le (h i)), b.cost_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hc
    obtain ⟨i, hi⟩ := not_forall.mp h
    let w j := p j - u j
    have hw : r ≤ b.cost w := by
      refine le_trans ?_ (b.le_cost w i)
      rw [show w i = C i by dsimp [w, u]; omega]
      exact ((div_lt_iff₀ (b.pos i)).mp (hC i)).le
    apply le_of_add_le_add_right (a := r)
    have eq : u + w=p := by
      funext j
      exact Nat.add_sub_of_le (Nat.sub_le _ _)
    refine (add_le_add_right hw _).trans ?_
    rwa [← b.cost_add, eq]
  let q i := u i / k
  have hq : b.cost q ≤ c := by
    rw [← mul_le_mul_iff_right₀ (Nat.cast_pos (α := ℝ) |>.mpr hk)]
    refine le_trans ?_ hu
    rw [mul_comm, ← b.cost_scale]
    exact b.cost_mono (fun i => Nat.div_mul_le_self _ _)
  have hmem : b.pack q ∈ b.menu c := ⟨q, hq, rfl⟩
  refine ⟨_, Set.pow_mem_pow hmem, ?_⟩
  rw [← b.pack_scale, ← b.pack_add]
  refine b.pack_dvd (fun i => ?_)
  change p i ≤ u i / k * k + (C i + k)
  have := Nat.div_add_mod (u i) k
  have := Nat.mod_lt (u i) hk
  have he : u i = p i - C i := rfl
  rw [mul_comm]
  omega

variable [Fintype S] [Nonempty S]

lemma tx_split (x y : Traj S m) (k : ℕ) (hk : 0 < k) (r : ℝ)
    (h : ∀ n, ∃ c : ℝ, 0 ≤ c ∧ x.atN n ⊆ b.menu (k * c + r) ∧ b.menu c ^ k ⊆ y.atN n) :
    Tx x y := by
  obtain ⟨z, hz, hs⟩ := b.split_budget k hk r
  have g : Tx x (y * Traj.konst z hz) := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨c, hc, hx, hy⟩ := h n
    obtain ⟨w, hw, d⟩ := hs c hc a (hx ha)
    exact ⟨w * z, Set.mul_mem_mul (hy hw) (Set.mem_singleton _), d⟩
  simpa using g.trans (tx_compatible.mul_left y (Tx.konst z hz))

theorem stable : Stable b.traj where
  entry {k} hk := by
    refine b.tx_split _ _ k hk k (fun n => ?_)
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine ⟨_, Nat.cast_nonneg (n / k), b.menu_mono ?_, Set.Subset.rfl⟩
    norm_cast
    have := Nat.div_add_mod n k
    have := Nat.mod_lt n hk
    omega
  exit {k} hk := by
    refine Tx.of_le (Traj.le_iff.mpr (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, traj_atN, traj_atN]
    refine (b.menu_pow _ k).trans (b.menu_mono ?_)
    exact_mod_cast Nat.mul_div_le n k

/-! #### Basket prices -/

variable {v : Traj S m → ℝ}

/-- Individual letter prices are controlled by basket price.
Taking powered rays and splitting from a powered basket avoids rounding losses. -/
lemma price_letter_le (hv : IsPrice Tx v) (i) :
    v (ray m (b.letter i)) ≤ b.weight i * v b.traj := by
  refine le_of_amortized (v b.traj) (fun l hl => ?_)
  let k := ⌈l * b.weight i⌉₊
  have hpos : 0 < l * b.weight i := mul_pos (Nat.cast_pos.mpr hl) (b.pos i)
  have hk : 0 < k := Nat.ceil_pos.mpr hpos
  have g : Tx (ray m (b.letter i) ^ l) (b.traj ^ k) := by
    refine b.tx_split _ _ k hk 0 (fun n => ?_)
    rw [Traj.pow_atN b.traj, traj_atN]
    refine ⟨n, Nat.cast_nonneg _, ?_, Set.Subset.rfl⟩
    rw [add_zero, ← ray_pow (b.allowed i), ray_atN ((b.allowed i).pow l),
      ← pow_mul, Set.singleton_subset_iff]
    refine b.pow_mem i _ ?_
    rw [Nat.cast_mul, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg n)
  rw [← hv.pow]
  refine (hv.mono g).trans ?_
  rw [hv.pow]
  refine (mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hpos.le).le
    (hv.nonneg tx_compatible _)).trans ?_
  rw [add_mul, mul_assoc, one_mul]

end Basket

theorem stable_ray [Fintype S] [Nonempty S] (ha : a.Allowed m) : Stable (ray m a) where
  entry {k} hk := by
    let z := Traj.konst (a ^ k) (ha.pow k)
    let y := Traj.sample hk (ray m a ^ k)
    have g : Tx (ray m a) (y * z) := by
      refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
      rw [ray_atN ha]
      rintro _ rfl
      change ∃ _ ∈ (ray m a ^ k).atN (n / k) * ({a ^ k} : Set (Obj S)), _
      rw [Traj.pow_atN, ray_atN ha, Set.singleton_pow, Set.singleton_mul_singleton,
        ← pow_mul, ← pow_add]
      exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.lt_div_mul_add hk).le⟩
    have h : Tx z 1 := Tx.konst _ _
    exact g.trans (by simpa only [mul_one] using tx_compatible.mul_left y h)
  exit {k} hk := by
    refine Tx.of_dvd (Eventually.of_forall (fun n => ?_))
    rw [Traj.sample_atN, Traj.pow_atN, ray_atN ha, ray_atN ha, Set.singleton_pow, ← pow_mul]
    rintro _ rfl
    exact ⟨_, Set.mem_singleton _, pow_dvd_pow _ (Nat.div_mul_le_self ..)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

variable {v : Traj S m → ℝ}

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

lemma Raw.wires_allowed (W : Wires S') : (Raw.wires W).obj.Allowed m := by
  rw [Raw.wires, Raw.pi_obj]
  exact Obj.allowed_prod _ (fun _ => Raw.edge_allowed _ _)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Plane
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instNonemptySubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instSetLikeObj _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_map _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.coe_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.mem_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_mul _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_one _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pow _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_pull _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_scale _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_single _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_sup _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.pay_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From obstructions on finite sets of sites to the planar height bound
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

open Tensor TensorPrice
open Filter

set_option maxHeartbeats 50000

theorem fence_plane {K} [Field K] [NumberField K] (H : Price K Plane)
    (h : ∀ {S} [Finite S] [Nonempty S] (f : S → Plane), FiniteObstruction K S (H.pull f)) :
    FiniteObstruction K Plane H := by
  intro X tX L v hn hv a ha δ hd fail
  -- As in Tensor/Flat/Complete
  obtain ⟨S, _, _, f, g, _, eg⟩ := Tropical.finite_sites _ L.finite_supp
  let M := L.map g
  have e : M.map f = L := by
    rw [← Layout.map_comp]
    exact (L.map_congr (g:=id) (fun x => eg x)).trans L.map_id
  apply h f M v hn hv a ha δ hd
  have eq : H.pull f (Raw.of M v).obj = H (Raw.of L v).obj := by rw [← e]; rfl
  filter_upwards [fail] with n h
  have en : (M.pow n).map f = L.pow n := by
    simp only [Layout.pow, Layout.map_pi, e]
  intro t
  obtain ⟨w, hw, g⟩ := h t
  refine ⟨w, hw, ?_⟩
  rw [eq]
  intro nz
  have mapnz : Obj.map f (Raw.of (M.pow n) (tpow v n - w)).obj ≠ 0 := by
    simpa using nz
  rw [← en] at g
  exact g mapnz

theorem height_of_fence (K : Subfield ℂ) [NumberField K]
    (H : Price K Plane) (p : Flat.Profile)
    (match_price : ∀ {X} [Finite X] [Nonempty X] (L : Layout Plane X) (v : X → K),
      p.ρ L (K.subtype ∘ v) = H.ρ (Raw.of L v).obj)
    (fence : FiniteObstruction K Plane H) : ThermalPrice.Height K p := by
  intro X tX ne L v hn hv a b δ hd ha fail
  have ice : ThermalPrice.ice p L (K.subtype ∘ v) = H (Raw.of L v).obj * Real.log 2 := by
    rw [ThermalPrice.ice, match_price, H.ρ_of (mt Raw.obj_zero.mp hn),
      Real.log_rpow (by norm_num)]
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u (t : LocalIndex K) : ℝ := t.elim b a / Real.log 2
  have hu : tax u < 0 := by
    rw [tax_neg_iff]
    simp only [u, Option.elim, ← add_div, ← Finset.sum_div]
    exact div_neg_of_neg_of_pos ha hp
  apply fence L v hn hv u hu (δ / Real.log 2) (div_pos hd hp)
  filter_upwards [fail] with n h
  have cheap (e : (Fin n → X) → K)
      (he : p.ρ (L.pow n) (K.subtype ∘ (tpow v n - e)) ≤
        Real.exp (n * (ThermalPrice.ice p L (K.subtype ∘ v) - δ))) :
      AtMost H (Raw.of (L.pow n) (tpow v n - e)).obj
        (n * (H (Raw.of L v).obj - δ / Real.log 2)) := by
    intro nz
    rw [match_price, H.ρ_of nz, ice, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2), Real.exp_le_exp] at he
    apply le_of_mul_le_mul_right _ hp
    rwa [mul_assoc (n:ℝ), sub_mul, div_mul_cancel₀ δ hp.ne']
  have conv (t) : 2 ^ (n * u t) = Real.exp (n * t.elim b a) := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_left_comm, mul_comm (Real.log 2),
      div_mul_cancel₀ _ hp.ne']
  intro t
  cases t with
  | none =>
    obtain ⟨e, he, k, d, odd, sz, hi⟩ := h.2
    refine ⟨e, fun i => ⟨-k, ?_, d, odd, hi i⟩, cheap e he⟩
    apply (Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2)).mp
    rw [conv, Real.rpow_intCast]
    exact sz
  | some σ =>
    obtain ⟨e, he, sz⟩ := h.1 σ
    refine ⟨e, ?_, cheap e he⟩
    rw [LocalBound, conv]
    exact (ThermalPrice.eu_sq (σ ∘ e)).symm.trans_le
      (pow_le_pow_left₀ (ThermalPrice.eu_nonneg _) sz 2)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Schanuel_TensorHeight_Existence
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence of a profile with a height obstruction

For each number field in ℂ containing i, we construct a tight conic
profile satisfying the height condition used in the Schanuel proof.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight

theorem HeightObstruction.of_estimates : TensorPrice.Laws → Cube.Amplification → HeightObstruction := by
  intro laws cube K _ _
  obtain ⟨H, metric, square, v, tight, conic, eq⟩ := cube K K.subtype
  exact ⟨v, tight, conic, height_of_fence K H v eq (fence_plane H
    (fun f => fence_square H metric square f))⟩

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I V W α β : Type}

theorem Env.card : Nat.card (Env α) = Nat.card α * (Nat.card α * 4)^4 := by
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fin]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

theorem HasPanelCert.assemblyStep [HasNames] : HasPanelCert :=
  ⟨fun M _ _ => ⟨PanelChecker.cert (HasNames.names M).some (HasNames.sums M 5).some⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Near
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar approximation modulo even integers

For the two-phase numerical diagonal in the crossing obstruction.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Near

variable {ε δ x y z : ℝ}

theorem trans (h : Near ε x y) (j : Near δ y z) : Near (ε + δ) x z := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := j
  refine ⟨a+b, ?_⟩
  rw [Int.cast_add,
    show x-z-2*((a:ℝ)+b) = (x-y-2*a)+(y-z-2*b) by linarith]
  exact (abs_add_le _ _).trans (add_le_add ha hb)

variable {ι : Type*} {s : Finset ι} {e f g : ι → ℝ}


theorem diag (h : Near ε x y) (hd : x = 1 + y) : 1 ≤ ε := by
  obtain ⟨i, hi⟩ := h
  rw [hd, add_sub_cancel_right] at hi
  suffices j : 1 ≤ |1 - 2*i| from le_trans (by exact_mod_cast j) hi
  rw [le_abs]
  omega

end Near

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Scale
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scale book for the modular tensor-network diagonal

One centralized parameter hierarchy. Towers and all budgets are natural
numbers. We are free to take `T` arbitrarily large. A compression will take
`T` rounds; `B i` denotes `2^(i*T)`; `L` is log number of processors;
`N` is number of processors; `n` is slots per cable. Typically a bound
polynomial in `n` is written as a `B` budget with an index somewhat larger
than `peak`, while a "low-degree" polynomial bound in `L` loses very
little on the `peak` scale. The parameters have extreme slack.

Even when using very large *concrete* budget indices in Lean we intend
*symbolic* manipulations (e.g. `B_add`). In particular avoid explicit
`x ^ d` for concrete huge `d`!
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Scale

variable (s : Scale)

/-- There is a scale with arbitrarily many rounds. -/
theorem exists_large (t : ℕ) : ∃ s : Scale, t ≤ s.T := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ, horizon ≤ f := ⟨_, le_rfl⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u : ℕ, t ≤ u ∧ 2*f ≤ u := ⟨max _ _, le_max_left .., le_max_right ..⟩
  let a := 2^(u*2)
  have h : u < a := lt_of_le_of_lt (show u ≤ u*2 by omega) Nat.lt_two_pow_self
  refine ⟨⟨a, fun i => 2^(i*a), fun _ => rfl, f, hf, by omega, ?_⟩, hu.trans h.le⟩
  change (2^(u*2))^f < 2^(1*a)
  rw [← Nat.pow_mul, Nat.one_mul]
  apply Nat.pow_lt_pow_right (by decide)
  rw [Nat.mul_assoc]
  apply lt_of_le_of_lt (Nat.mul_le_mul_left u hu')
  calc
    u * u < 2^u * 2^u := Nat.mul_self_lt_mul_self Nat.lt_two_pow_self
    _ = a := by rw [← Nat.pow_add, ← Nat.mul_two]

end Scale
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

/-! ### Monotonicity and composition -/

variable {S D E : Signals σ} {w k : ℕ}

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

namespace Digits
variable {x : σ → ℤ}

theorem congr (h : Digits w S k x) {y : σ → ℤ} (he : ∀ s, x s = y s) : Digits w S k y :=
  (funext he : x = y) ▸ h

end Digits

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_Final
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this

theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLLogic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: Boolean calculus

This file provides composition rules for `Bit` and `Test`, quantifiers over
a finite type (or finset), and the indexing rules (`pull`, `comp`, `extend`).
Case splits combine potentially partial witnesses (`by_cases`, `cover`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}

/-! ### Parallel derivations -/

namespace Test
variable {P Q : σ → Prop}

theorem bex (t : Finset I) {R : I → σ → Prop}
    (h : ∀ i ∈ t, Test w S k (R i)) :
    Test w S (t.card * (k+1)) (fun s => ∃ i ∈ t, R i s) := by
  induction t using Finset.induction_on with
  | empty =>
    simpa using (const False : Test w S 0 _)
  | @insert i t hi ih =>
    have g := (h i (by simp)).or (ih (fun j hj => h j (by simp [hj])))
    refine (g.congr (by simp)).mono ?_
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    omega

theorem ex [Finite I] {R : I → σ → Prop} (h : ∀ i, Test w S k (R i)) :
    Test w S (Nat.card I * (k+1)) (fun s => ∃ i, R i s) := by
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using bex Finset.univ (fun i _ => h i)

end Test

/-! ### Change of indexing set -/

/-! ### Decisions -/

theorem Codec.Easy.ite {c : Codec α} {P : σ → Prop} [DecidablePred P] {x y : σ → α}
    (h : Test w S k P) (g : c.Easy w S l x) (i : c.Easy w S m y) :
    c.Easy w S (k+l+m+1) (fun s => if P s then x s else y s) :=
  fun j => (Bit.ite h (g j) (i j)).congr (by intro s; by_cases t : P s <;> simp [t])

/-! ### Structured labels -/

namespace Codec

variable {c : Codec α} {d : Codec β} {x y : σ → α}

/-! ### Repacking -/

theorem easy_equiv_iff {e : β ≃ α} {z : σ → β} :
    (c.equiv e).Easy w S k z ↔ c.Easy w S k (fun s => e (z s)) := Iff.rfl

/-! ### Product -/

/-! ### Array -/

/-! ### Option -/

/-! ### Tagged sum -/

end Codec

/-! ### Array indexing on derived values -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_DSLArithmetic
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit bookkeeping: arithmetic

Derived rules for integer-valued and natural-valued signals. Intermediate
`Low` form tracks a shared derivation of a whole low segment. This allows
iterated sums without intermediate size assumptions: only the final result
needs a bound.

Uses `Int.testBit` (rooted in the natural binary API) throughout, with a
ripple step on `Int.bit`; raw finite words and signed values are linked too.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ τ α β I : Type}
variable {S : Signals σ} {w k l m : ℕ}
 {n : ℕ}

/-! ### Signed arithmetic -/

namespace Codec

theorem easy_signed_iff {x : σ → Signed n} :
    (signed n).Easy w S k x ↔ Digits w S k (fun s => (x s).val) :=
  ⟨fun h => Digits.of_small (fun i hi => h ⟨i,hi⟩) (fun s => (x s).property),
   fun h i => h i.val⟩

end Codec

theorem Digits.signed {x : σ → ℤ} (h : Digits w S k x) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) :
    (Codec.signed n).Easy w S k (fun s => ⟨x s,hx s⟩) := Codec.easy_signed_iff.mpr h

theorem Digits.eq {x y : σ → ℤ} (h : Digits w S k x) (g : Digits w S l y) (n : ℕ)
    (hx : ∀ s, (x s).natAbs ≤ 2^n) (hy : ∀ s, (y s).natAbs ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using (h.signed n hx).eq_s845 (g.signed n hy)

/-! ### Naturals -/

namespace NDigits

variable {x y : σ → ℕ}

theorem mono (h : NDigits w S k x) (hk : k ≤ l) : NDigits w S l x := h.cast.mono hk

theorem add (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s + y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+2)) (fun s => x s + y s) := by
  simp only [NDigits, Nat.cast_add]
  apply h.cast.add_s845 g.cast n
  intro s
  rw [← Nat.cast_add, Int.natAbs_natCast]
  exact bd s

theorem mul (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (bd : ∀ s, x s * y s ≤ 2^n) :
    NDigits w S ((n+2)*(k+l+3*(n+2))) (fun s => x s * y s) := by
  simp only [NDigits, Nat.cast_mul]
  apply h.cast.mul_s845 g.cast n
  intro s
  rw [← Nat.cast_mul, Int.natAbs_natCast]
  exact bd s

theorem eq (h : NDigits w S k x) (g : NDigits w S l y) (n : ℕ)
    (hx : ∀ s, x s ≤ 2^n) (hy : ∀ s, y s ≤ 2^n) :
    Test w S ((n+2)*(k+l+2)) (fun s => x s = y s) := by
  simpa using h.cast.eq g.cast n (by simpa) (by simpa)

end NDigits

/-! ### Unsigned words -/

namespace Codec

theorem easy_fin_iff {x : σ → Fin m} :
    (fin m).Easy w S k x ↔ NDigits w S k (fun s => (x s).val) := by
  refine ⟨fun h i => ?_, fun h i => h i.val⟩
  cases lt_or_ge i (Nat.clog 2 m) with
  | inl hi => exact h ⟨i,hi⟩
  | inr hi => exact (Bit.const false).congr (fun s => (finBit_hi (x s) hi).symm)

theorem Easy.fin_val {x : σ → Fin m} (h : (fin m).Easy w S k x) :
    NDigits w S k (fun s => (x s).val) := easy_fin_iff.mp h

end Codec

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_MesoSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certification of a mesoscopic partition

After the first compression in the diagonal argument the graph summed over
is large, with low but nonzero genus (coming from hypercube wiring by
cables). Here we want a certificate as in the bounded-scale separator, now
with the test and key functions themselves of low bit complexity.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-! ### Environment codec -/

namespace Codec

variable {σ α β : Type} {c : Codec α} {w k : ℕ} {S : Signals σ} {z : σ → Env α}

theorem easy_env_iff :
    c.env.Easy w S k z ↔ c.Easy w S k (fun x => (z x).self) ∧
      ∀ i, (c.prod port).Easy w S k (fun x => (z x).nbr i) := by
  rw [env, easy_equiv_iff, easy_prod_iff, easy_pi_iff]
  rfl

theorem Easy.self (h : c.env.Easy w S k z) :
    c.Easy w S k (fun x => (z x).self) :=
  (easy_env_iff.mp h).1

theorem Easy.nbr (h : c.env.Easy w S k z) (i : Port) :
    (c.prod port).Easy w S k (fun x => (z x).nbr i) :=
  (easy_env_iff.mp h).2 i

end Codec

/-! ### Specification -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

variable {G p}

variable {n : V → Fin M}

theorem stat_card : Nat.card Stat = 3074 := by
  simp [Nat.card_eq_fintype_card, Stat, DartStat, Trial]

theorem card (M : ℕ) : Nat.card (Label M) ≤ (M+2)^expn := by
  rw [Nat.card_prod, Nat.card_fun, stat_card, expn, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simp only [Header, Nat.card_prod, Nat.card_fin, Nat.card_fun, Trial]
    rw [show 1028 = 1 + (1 + (2 + 1024)) from rfl, pow_add, pow_add, pow_add, pow_one]
    generalize 1024 = z
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by rw [pow_two, mul_add, add_mul]; omega)
        (Nat.pow_le_pow_left (by omega : M ≤ M+2) z)))
  · generalize 3074 = z
    refine Nat.pow_le_pow_left ((sums M).card.trans ?_) _
    rw [show 30 = 3 * 10 from rfl, pow_mul]
    apply Nat.pow_le_pow_left
    rw [show 3=2+1 from rfl, pow_succ]
    have : 4 ≤ (M+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ M+2) 2
    exact le_trans (by omega) (Nat.mul_le_mul_right (M+2) this)

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {M t : ℕ}

variable {V : Type} [Fintype V]

variable (G : Map V) (n : V → Fin M)

theorem card (M t : ℕ) :
    Nat.card (Label M t) ≤ (M+2)^(t+1 + Round.expn * t) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_fin, Nat.card_fin, Nat.card_fin, pow_add (M+2), pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_left (Round.card M) _)

end Separator

open Separator in
theorem HasSeparator.assemblyStep : HasSeparator where
  scheme a := by
    let Q := 2*a
    let b := 4*Q
    have hb : 4 * Q ≤ 2^b := (Nat.lt_two_pow_self).le
    refine ⟨1025^(4096*b) * (Q*4+1), _, ?_, fun M =>
      ⟨Separator.scheme M Q b le_rfl hb le_rfl, Separator.card M (4096*b)⟩⟩
    exact Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorGraded
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# DSL bookkeeping with coarse grades

Take a sequence of fuel budgets, growing by (at least) a fixed power per
grade. We can infer the cost grade of a DSL expression as we build it up,
and typically only have to insert explicit budget proofs at the leaves,
or when changing grades. Thread width bounds along (for codec lengths, and
bit widths of quantities).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

variable {σ α β I : Type}

namespace Budget
variable (b : Budget) {n m : ℕ}

theorem pow' (n : ℕ) {k} (hk : k ≤ 32) : b.fuel n ^ k ≤ b.fuel (n+1) :=
  le_trans (Nat.pow_le_pow_right (by have := b.big n; omega) hk) (b.pow n)

theorem jump (n) : 4096 * b.fuel n ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ (b.big n)
  _ ≤ _ := b.pow' n (by decide)

theorem mono : Monotone b.fuel :=
  monotone_nat_of_le_succ fun n => by have := b.jump n; omega

theorem base (n) : b.fuel 0 ≤ b.fuel n := b.mono (Nat.zero_le _)

theorem left (n m) : b.fuel n ≤ b.fuel (max n m) := b.mono (le_max_left ..)
theorem right (n m) : b.fuel m ≤ b.fuel (max n m) := b.mono (le_max_right ..)

theorem add_two (n m) :
    b.fuel n + b.fuel m + 1 ≤ b.fuel (max n m + 1) := by
  have := b.jump (max n m)
  have := b.left n m
  have := b.right n m
  have := b.big n
  omega

theorem add_three (n m l) :
    b.fuel n + b.fuel m + b.fuel l + 1 ≤ b.fuel (max n (max m l) + 1) := by
  have := b.jump (max n (max m l))
  have := b.left n (max m l)
  have := b.right n (max m l)
  have := b.left m l
  have := b.right m l
  have := b.big n
  omega

theorem square (n) : 4096 * b.fuel n ≤ b.fuel n ^ 2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (b.big n)

theorem repeat_cost {n k l} (hk : k ≤ b.fuel n) (hl : l ≤ b.fuel n ^ 2) :
    k * l ≤ b.fuel (n+1) := calc
  _ ≤ b.fuel n ^ (2+1) := by rw [pow_succ, mul_comm _ (b.fuel n)]; exact Nat.mul_le_mul hk hl
  _ ≤ _ := b.pow' n (by decide)

theorem repeats (n) {k} (hk : k ≤ b.fuel 0) :
    k * (b.fuel n + 1) ≤ b.fuel (n+1) :=
  b.repeat_cost (hk.trans (b.base n)) (by have := b.big n; have := b.square n; omega)

end Budget

variable {b : Budget} {S : Source σ} {n m l : ℕ}
variable {c : Codec α} {d : Codec β} {e : Codec I}

namespace Recognize

theorem mono (h : Recognize b n c) (le : n ≤ m) : Recognize b m c :=
  ⟨h.fast.mono (b.mono le)⟩

theorem prod (h : Recognize b n c) (g : Recognize b m d) :
    Recognize b (max n m + 1) (c.prod d) :=
  ⟨(h.fast.prod g.fast).mono (b.add_two ..)⟩

theorem array [Finite I] (h : Recognize b n c) (hI : Nat.card I ≤ b.fuel 0) :
    Recognize b (n+1) (Codec.pi (fun _ : I => c)) :=
  ⟨(Codec.Fast.pi (fun _ => h.fast)).mono (b.repeats _ hI)⟩

end Recognize

variable {P Q : σ → Prop}

namespace Query

theorem const (p : Prop) : Query S 0 (fun _ => p) := ⟨.const p⟩

theorem mono (h : Query S n P) (le : n ≤ m) : Query S m P :=
  ⟨h.test.mono (S.b.mono le)⟩

theorem congr (h : Query S n P) (he : ∀ s, P s ↔ Q s) : Query S n Q :=
  ⟨h.test.congr he⟩

theorem not (h : Query S n P) : Query S (n+1) (fun s => ¬P s) :=
  ⟨h.test.not.mono (by have := S.b.big n; have := S.b.jump n; omega)⟩

theorem and (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∧ Q s) :=
  ⟨(h.test.and g.test).mono (S.b.add_two ..)⟩

theorem or (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s ∨ Q s) :=
  ⟨(h.test.or g.test).mono (S.b.add_two ..)⟩

theorem imp (h : Query S n P) (g : Query S m Q) :
    Query S (max n m + 1) (fun s => P s → Q s) :=
  ⟨(h.test.imp_s845 g.test).mono (S.b.add_two ..)⟩

variable [Finite I] {R : I → σ → Prop}

theorem all (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∀ i, R i s) :=
  ⟨(Test.all (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩

theorem ex (hI : Nat.card I ≤ S.b.fuel 0) (h : ∀ i, Query S n (R i)) :
    Query S (n+1) (fun s => ∃ i, R i s) :=
  ⟨(Test.ex (fun i => (h i).test)).mono (S.b.repeats _ hI)⟩

end Query

namespace Access
variable {x y : σ → α}

theorem mono (h : Access S n c x) (le : n ≤ m) : Access S m c x :=
  ⟨h.len.trans (S.b.mono le), h.easy.mono (S.b.mono le)⟩

theorem prod {z : σ → β} (h : Access S n c x) (g : Access S m d z) :
    Access S (max n m + 1) (c.prod d) (fun s => (x s, z s)) := by
  have add := S.b.add_two n m
  exact ⟨by rw [Codec.len_prod]; exact (Nat.add_le_add h.len g.len).trans (by omega),
    (h.easy.mono (by omega)).prod_s845 (g.easy.mono (by omega))⟩

theorem fst {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n c (fun s => (z s).1) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.fst⟩

theorem snd {z : σ → α × β} (h : Access S n (c.prod d) z) :
    Access S n d (fun s => (z s).2) :=
  ⟨(by rw [Codec.len_prod]; omega : _ ≤ (c.prod d).len).trans h.len, h.easy.snd⟩

theorem get [Finite I] {z : σ → I → α}
    (h : Access S n (Codec.pi fun _ : I => c) z) (i : I) :
    Access S n c (fun s => z s i) := by
  refine ⟨le_trans ?_ h.len, h.easy.apply_s845 i⟩
  exact Nat.card_le_card_of_injective (fun j => ⟨i, j⟩) (fun _ _ he => congrArg (fun z => z.2) he)

theorem eq (h : Access S n c x) (g : Access S m c y) :
    Query S (max n m + 1) (fun s => x s = y s) := by
  refine ⟨(h.easy.eq_s845 g.easy).mono (S.b.repeat_cost (h.len.trans (S.b.left n m)) ?_)⟩
  have := S.b.left n m
  have := S.b.right n m
  have := S.b.big n
  have := S.b.square (max n m)
  omega

theorem eq_const (h : Access S n c x) (a : α) :
    Query S (n+1) (fun s => x s = a) := by
  refine ⟨(h.easy.eq_const_s845 a).mono (S.b.repeat_cost h.len ?_)⟩
  have := S.b.big n
  have := S.b.square n
  omega

theorem ite [DecidablePred P] (h : Query S n P) (g : Access S m c x) (f : Access S l c y) :
    Access S (max n (max m l) + 1) c (fun s => if P s then x s else y s) :=
  ⟨g.len.trans (S.b.mono (by omega)), (Codec.Easy.ite h.test g.easy f.easy).mono (S.b.add_three ..)⟩

end Access

namespace Amount
variable {x y : σ → ℕ}

theorem const (k : ℕ) (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S 0 (fun _ => k) :=
  ⟨fun _ => hk, .const _⟩

theorem tiny (k : ℕ) (hk : k ≤ 4096 := by decide) : Amount S 0 (fun _ => k) :=
  const k ((hk.trans (S.b.big _)).trans Nat.lt_two_pow_self.le)

theorem mono (h : Amount S n x) (le : n ≤ m) : Amount S m x :=
  ⟨fun s => (h.bound s).trans (Nat.pow_le_pow_right (by decide) (S.b.mono le)),
    h.digits.mono (S.b.mono le)⟩

theorem ite [DecidablePred P] (h : Query S n P) (g : Amount S m x) (f : Amount S l y) :
    Amount S (max n (max m l) + 1) (fun s => if P s then x s else y s) := by
  refine ⟨fun s => ?_, ?_⟩
  · split
    · exact (g.mono (by omega)).bound s
    · exact (f.mono (by omega)).bound s
  · exact ((Digits.ite_s845 h.test g.digits f.digits).mono (S.b.add_three ..)).congr
      (fun s => by cases Decidable.em (P s) <;> simp [*])

end Amount

variable [Numeric]

theorem Access.val {k} {x : σ → Fin k} (h : Access S n (Codec.fin k) x) :
    Amount S n (fun s => (x s).val) :=
  Numeric.val h

namespace Amount
variable {x y : σ → ℕ}

theorem scale (h : Amount S n x) {k : ℕ} (hk : k ≤ 2 ^ S.b.fuel 0) :
    Amount S (n+1) (fun s => k * x s) :=
  Numeric.scale h hk

theorem add (h : Amount S n x) (g : Amount S m y) :
    Amount S (max n m + 1) (fun s => x s + y s) :=
  Numeric.add (h.mono (le_max_left ..)) (g.mono (le_max_right ..))

theorem lt (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s < y s) :=
  Numeric.lt (h.mono (le_max_left ..)) (g.mono (le_max_right ..))

theorem le (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s ≤ y s) :=
  Numeric.le (h.mono (le_max_left ..)) (g.mono (le_max_right ..))

theorem eq (h : Amount S n x) (g : Amount S m y) :
    Query S (max n m + 1) (fun s => x s = y s) :=
  Numeric.eq (h.mono (le_max_left ..)) (g.mono (le_max_right ..))

end Amount
end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_fin _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

theorem ports {b : Budget} : Nat.card Port ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem trials {b : Budget} : Nat.card Trial ≤ b.fuel 0 := by
  rw [Nat.card_fin]; exact le_trans (by decide) (b.big _)

theorem stats {b : Budget} : Nat.card Round.Stat ≤ b.fuel 0 := by
  rw [Round.stat_card]; exact le_trans (by decide) (b.big _)

theorem four {b : Budget} : 4 ≤ 2 ^ b.fuel 0 :=
  le_trans (le_trans (by decide) (b.big _)) Nat.lt_two_pow_self.le

variable [Numeric]

theorem recognize {b : Budget} (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) :
    Recognize b 8 (alphabet M t) := by
  have name := Numeric.fin b M (by omega)
  have v := Numeric.fin b (M+1) (by omega)
  have d := Numeric.fin b (4*M+1) room
  have tot := Numeric.fin b (M*4+1) (by omega)
  have rows := (name.prod (Numeric.fin b 4 four)).prod (tot.prod tot)
  have head := name.prod (v.prod (d.prod (name.array trials)))

  have one := head.prod (rows.array stats)
  have small : Nat.card (Fin (t+1)) ≤ b.fuel 0 := by simpa
  have small' : Nat.card (Fin t) ≤ b.fuel 0 := by rw [Nat.card_fin]; omega
  exact (name.array small).prod (one.array small')

theorem add4 {n} {x : Port → σ → ℕ} (h : ∀ i, Amount S n (x i)) :
    Amount S (n+3) (fun s => ∑ i, x i s) := by
  simp only [Fin.sum_univ_four]
  exact ((((h 0).add (h 1)).add (h 2)).add (h 3)).mono (by omega)

/-! ## Tree checks -/

theorem port_const (i : Port) : Access S 1 port (fun _ => i) :=
  ⟨(Numeric.fin S.b 4 four).fast.len_le, .const _⟩

theorem parentTest {e : σ → Env (Parent.Label M)} (h : Info S 14 (label M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true)) :
    Query S 23 (fun s => Parent.Test (e s) (r s)) := by
  have depth := h.self.fst.val
  have up (i) := (h.nbr i).fst.val.add (.tiny 1)
  have p := h.self.snd
  have all := Query.all ports (fun i => depth.le (up i))
  have atRoot := hr.imp ((depth.eq (.tiny 0)).and (p.eq_const 0))
  have chosen := Query.all ports (fun i => (p.eq_const i).imp (depth.eq (up i)))
  have chosen' : Query S 18 (fun s =>
      Parent.depth (e s).self = Parent.depth ((e s).nbr (e s).self.2).1 + 1) := by
    refine chosen.congr ?_
    intro s
    exact ⟨fun hc => hc _ rfl, fun hc i hi => hi ▸ hc⟩
  have tie := Query.all ports (fun i =>
    (depth.eq (up i)).imp (p.val.le (port_const i).val))
  have notRoot : Query S 15 (fun s => r s = false) := hr.not.congr (by simp)
  exact (all.and (atRoot.and (notRoot.imp (chosen'.and tie)))).mono (by decide)

theorem sumTest {e : σ → Env (Round.sums M).alphabet} (h : Info S 14 (sumRow M) e)
    {r : σ → Bool} (hr : Query S 14 (fun s => r s = true))
    {w} (hw : Amount S 24 w) :
    Query S 28 (fun s => (Round.sums M).test (e s) (r s) (w s)) := by
  have labelInfo : Info S 14 (label M) (fun s => (e s).map Prod.fst) :=
    ⟨h.self.fst, fun i => (h.nbr i).fst, h.side⟩
  have read (i) : Amount S 18 (fun s => Parent.read (e s) i) := by
    have p := (h.nbr i).fst
    have sends := (p.fst.val.eq (.tiny 0)).not.and ((h.side i).eq p.snd)
    exact Amount.ite sends (h.nbr i).snd.fst.val (.tiny 0)
  have subtree := h.self.snd.fst
  have total := h.self.snd.snd
  have eq := subtree.val.eq (hw.add (add4 read))
  have base := hr.imp (total.val.eq subtree.val)
  have agree := Query.all ports (fun i => total.eq (h.nbr i).snd.snd)
  exact ((parentTest labelInfo hr).and eq).and (base.and agree)

theorem mask {α : Type} {c : Codec α} {e : σ → Env (Fin M × α)}
    (h : Info S 12 ((Codec.fin M).prod c) e) :
    Info S 14 c (fun s => Block.mask (e s)) := by
  have next (i : Port) : Access S 14 (c.prod port)
      (fun s => (Block.mask (e s)).nbr i) :=
    Access.ite ((h.nbr i).fst.eq h.self.fst)
      ((h.nbr i).snd.prod (h.side i))
      (h.self.snd.prod (port_const i))
  exact ⟨h.self.snd.mono (by decide), fun i => (next i).fst, fun i => (next i).snd⟩

/-! ## Header stats and checks -/

theorem load {a} (h : Access S 12 (header M) a) (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Amount S 14 (fun s => Round.loadOf Q (a s)) :=
  ((h.snd.snd.fst.val.scale (by omega : Q ≤ 2 ^ S.b.fuel 0))).add h.snd.fst.val

theorem counts {i j a b} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a) (hj : Access S 12 (Codec.fin M) j)
    (hb : Access S 12 (header M) b)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.DartStat) :
    Query S 19 (fun u => Round.counts Q (i u) (a u) (j u) (b u) s) := by
  have target := ha.snd.snd.snd
  rcases s with _| (k|(k|k))
  · exact (Query.const True).mono (by decide)
  · exact (hj.val.lt (target.get k).val).mono (by decide)
  · exact (hj.eq (target.get k)).mono (by decide)
  · have la := load ha room
    have lb := load hb room
    have earlier := (la.lt lb).or ((lb.eq la).and (hj.val.lt hi.val))
    exact (hj.eq (target.get k)).and (earlier.and (hb.fst.eq hj))

theorem weight {e} (h : Info S 12 ((Codec.fin M).prod (header M)) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (s : Round.Stat) :
    Amount S 24 (fun u => Round.weight Q (e u) s) := by
  classical
  cases s with
  | none => exact (Amount.tiny 1).mono (by decide)
  | some s =>
    have i := h.self.fst
    have j (t) := (h.nbr t).fst
    have chosen (t) := (i.eq (j t)).not.and
      (counts i h.self.snd (j t) (h.nbr t).snd room s)
    exact add4 (fun t => Amount.ite (chosen t) (.tiny 1) (.tiny 0))

theorem hit {i x d below mass} (hi : Access S 12 (Codec.fin M) i)
    (k : Trial) (hd : Amount S 12 d) (hx : Access S 12 (Codec.fin M) x)
    (hb : Amount S 12 below) (hm : Amount S 12 mass) :
    Query S 18 (fun u => Hit (i u) k (d u) (x u) (below u) (mass u)) := by
  have room : 1024 ≤ 2 ^ S.b.fuel 0 :=
    le_trans (le_trans (by decide) (S.b.big 0)) Nat.lt_two_pow_self.le
  have idx := hd.scale (k.isLt.le.trans room)
  have interval := ((hb.scale room).le idx).and (idx.lt ((hb.add hm).scale room))
  have dz := hd.eq (.tiny 0)
  exact (dz.imp (hx.eq hi)).and (dz.not.imp interval)

theorem check {i a} (hi : Access S 12 (Codec.fin M) i)
    (ha : Access S 12 (header M) a)
    {z : σ → Round.Stat → ℕ} (hz : ∀ s, Amount S 12 (fun u => z u s))
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 24 (fun u => Round.Check Q (i u) (a u) (z u)) := by
  have vol := ha.snd.fst.val
  have deg := ha.snd.snd.fst.val
  have target := ha.snd.snd.snd
  have x := ha.fst
  have quant := Query.all trials fun k =>
    hit hi k deg (target.get k) (hz (some (Round.less k))) (hz (some (Round.mass k)))
  have ok (k) := (load ha room).lt ((hz (some (Round.eligible k))).scale room)
  have center := (Query.all trials (fun k => (ok k).not)).and (x.eq hi)
  have first := Query.ex trials (fun k => (ok k).and ((x.eq (target.get k)).and
    (Query.all trials (fun l => (ok l).imp (Query.const (k ≤ l))))))
  exact (vol.eq (hz none)).and ((deg.eq (hz (some none))).and (quant.and (center.or first)))

theorem roundTest {e} (h : Info S 11 (roundInput M) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) :
    Query S 31 (fun u => Round.Test Q (e u)) := by
  have heads : Info S 12 ((Codec.fin M).prod (header M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.1)) :=
    ⟨h.self.snd.fst.prod h.self.snd.snd.fst,
      fun t => (h.nbr t).snd.fst.prod (h.nbr t).snd.snd.fst,
      fun t => (h.side t).mono (by decide)⟩
  have i := heads.self.fst
  have a := heads.self.snd
  have rows (s : Round.Stat) : Info S 12 ((Codec.fin M).prod (sumRow M))
      (fun u => (e u).map fun r => (r.2.1, r.2.2.2 s)) :=
    ⟨h.self.snd.fst.prod (h.self.snd.snd.snd.get s),
      fun t => (h.nbr t).snd.fst.prod ((h.nbr t).snd.snd.snd.get s),
      fun t => (h.side t).mono (by decide)⟩
  have agree := Query.all ports (fun t =>
    ((heads.nbr t).fst.eq i).imp (a.eq (heads.nbr t).snd))

  have root : Query S 14 (fun u => decide ((e u).self.1 = (e u).self.2.1) = true) :=
    ((h.self.fst.eq h.self.snd.fst).mono (by decide)).congr (by simp)
  have sums := Query.all stats (fun s => sumTest (mask (rows s)) root (weight heads room s))
  have eqs := check i a
    (z := fun u s => (Round.sums M).total ((e u).self.2.2.2 s))
    (fun s => (rows s).self.snd.snd.snd.val) room
  exact agree.and (sums.and eqs)

/-! ## Iteration -/

theorem test {e} (h : Info S 9 (input M t) e)
    (room : 1024*Q ≤ 2 ^ S.b.fuel 0) (time : t ≤ S.b.fuel 0) :
    Query S 34 (fun u => Separator.Test Q (e u)) := by
  have rd (i : Fin t) : Info S 11 (roundInput M)
      (fun u => (e u).map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) :=
    ⟨h.self.fst.prod ((h.self.snd.fst.get i.castSucc).prod (h.self.snd.snd.get i)),
      fun j => (h.nbr j).fst.prod
        (((h.nbr j).snd.fst.get i.castSucc).prod ((h.nbr j).snd.snd.get i)),
      fun j => (h.side j).mono (by decide)⟩
  have p := h.self.snd.fst
  have steps := Query.all (by simpa using time : Nat.card (Fin t) ≤ S.b.fuel 0)
    (fun i => (roundTest (rd i) room).and
      ((p.get i.succ).eq (h.self.snd.snd.get i).fst.fst))
  exact ((p.get 0).eq h.self.fst).and steps

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply_s845 (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

set_option maxRecDepth 4000000 in
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoShrink s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) OAI.NumberTheory.Transcendence.Tensor.Diagonal.gap)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat
    (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
    (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.false
    (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.false (@OfNat.ofNat Nat
    (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s)))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (nat_lit 4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 1025) (instOfNatNat (nat_lit 1025))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 11)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s
    (nat_lit 1025) (nat_lit 11) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096)
    (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))
    (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)
    (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s
    (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s
    (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0)
    (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))
    (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
    (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0)
    (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoSize s) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))))
    (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 950) (instOfNatNat (nat_lit 950))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (by rename_i ec_h0; exact (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (@OfNat.ofNat Nat (nat_lit 34) (instOfNatNat (nat_lit 34)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 32) (instOfNatNat (nat_lit 32))) (@OfNat.ofNat Nat (nat_lit 34) (instOfNatNat (nat_lit 34)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoBudget s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1496577676626844588240573268701473812127674924007424000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.mesoNames s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 4) (nat_lit 2) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 20) (instOfNatNat (nat_lit 20))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000)))))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s)) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.Q s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1024) (instOfNatNat (nat_lit 1024))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1024) (nat_lit 10) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 902) (instOfNatNat (nat_lit 902))))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000)))))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (by rename_i ec_h0; exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s)) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.depth s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 905) (instOfNatNat (nat_lit 905)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_pow s Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 905) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.T s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_T s)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 1) (nat_lit 409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Diagonal_SeparatorNumeric
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fuel grades for DSL arithmetic
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Graded

theorem cost {b : Budget} {n x y : ℕ}
    (hx : 4096 ≤ b.fuel n → x ≤ 32 * b.fuel n)
    (hy : 4096 ≤ b.fuel n → y ≤ 32 * b.fuel n) :
    x * y < b.fuel (n+1) := by
  have big := b.big n
  have lt : 32 * b.fuel n < b.fuel n ^ 2 := lt_of_lt_of_le (by omega) (b.square n)
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt
    ((hx big).trans_lt lt) ((hy big).trans_lt lt))
  rw [←pow_add]
  exact b.pow' n (by decide)

theorem Amount.nd {σ : Type} {S : Source σ} {n : ℕ} {x} (h : Amount S n x) :
    NDigits S.b.w S.inputs (S.b.fuel n) x := h.digits

theorem Numeric.assemblyStep : Numeric where
  fin b k hk := by
    have := (Nat.clog_le_iff_le_pow (by decide)).mpr hk
    have := b.big 0
    have : 4096 * b.fuel 0 ≤ b.fuel 1 := b.jump 0
    exact ⟨(Codec.fast_fin k).mono (by omega)⟩
  val {_ _ n k x} h := by
    have len := h.len
    rw [Codec.len_fin, Nat.clog_le_iff_le_pow (by decide)] at len
    exact ⟨fun s => (x s).isLt.le.trans len, h.easy.fin_val⟩

  add {_ S n x y} h g := by
    have bd (s) : x s + y s ≤ 2 ^ (S.b.fuel n + 1) := by
      rw [pow_succ, mul_two]
      exact Nat.add_le_add (h.bound s) (g.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      (h.nd.add g.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  scale {_ S n x} h {k} hk := by
    have bd (s) : k * x s ≤ 2 ^ (S.b.fuel n + S.b.fuel n) := by
      rw [pow_add]
      exact Nat.mul_le_mul
        (hk.trans (Nat.pow_le_pow_right (by decide) (S.b.base n))) (h.bound s)
    have := S.b.big n
    have := S.b.jump n
    exact ⟨fun s => (bd s).trans (Nat.pow_le_pow_right (by decide) (by omega)),
      ((NDigits.const (k := 0) k).mul h.nd _ bd).mono (cost (by omega) (by omega)).le⟩
  lt h g := ⟨(h.nd.lt g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩
  le h g := ⟨(h.nd.le g.nd _ h.bound g.bound).mono (cost (by omega) (by omega))⟩
  eq h g := ⟨(h.nd.eq g.nd _ h.bound g.bound).mono (cost (by omega) (by omega)).le⟩

end Graded
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

theorem ind_of_true {P : Prop} (h : P) : ind P = 1 := by simp [h]

theorem ind_of_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [h]

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases h : P <;> simp [h]

theorem ind_forall {I : Type} [Fintype I] (P : I → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_of_true h]
    exact (Finset.prod_eq_one fun i _ => ind_of_true (h i)).symm
  · rw [ind_of_false h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_of_false hi)).symm

theorem ind_exists [Fintype X] {P : X → Prop}
    (hu : ∀ x y, P x → P y → x = y) :
    ind (∃ x, P x) = ∑ x, ind (P x) := by
  by_cases h : ∃ x, P x
  · rw [ind_of_true h]
    obtain ⟨x, hx⟩ := h
    rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
    · exact (ind_of_true hx).symm
    · exact fun y _ hne => ind_of_false fun hy => hne (hu _ _ hy hx)
  · rw [ind_of_false h]
    exact (Finset.sum_eq_zero fun x _ => ind_of_false (not_exists.mp h x)).symm

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

namespace Pays

theorem tp (h : Pays L P c) : TP L (fun x => ind (P x)) c := h

theorem mono (h : Pays L P c) (hc : c ≤ c') : Pays L P c' :=
  h.tp.mono hc

variable [Finite X]

theorem both {Q : X → Prop} (h : Pays L P c) (k : Pays L Q c') :
    Pays L (fun x => P x ∧ Q x) (c + c') :=
  (h.tp.mul k.tp).congr fun _ => (ind_and ..).symm

theorem all {I : Type} [Fintype I] {P : I → X → Prop} {c : I → ℝ}
    (h : ∀ i, Pays L (P i) (c i)) :
    Pays L (fun x => ∀ i, P i x) (∑ i, c i) :=
  (TP.prod fun i _ => (h i).tp).congr fun _ => (ind_forall _).symm

theorem both_zero {Q : X → Prop} (h : Pays L P 0) (k : Pays L Q 0) :
    Pays L (fun x => P x ∧ Q x) 0 := by
  simpa using h.both k

theorem all_zero {I : Type} [Finite I] {P : I → X → Prop}
    (h : ∀ i, Pays L (P i) 0) :
    Pays L (fun x => ∀ i, P i x) 0 := by
  let := Fintype.ofFinite I
  simpa using all h

theorem pull (h : Pays L P c) {f : X' → X} (hf : L'.Local L f) :
    Pays L' (fun x => P (f x)) c :=
  h.tp.pull hf

theorem site (s : Plane) (h : L.At s P) : Pays L P 0 :=
  (h.then_apply ind).tp

omit [Finite X] in
theorem eq {A : Type} [Finite A] {f g : X → A} {s t : Plane}
    (hf : L.At s f) (hg : L.At t g) :
    Pays L (fun x => f x = g x) (dist s t * bits A) :=
  (tp_wire s t A).pull (hf.local_atom.prod hg.local_atom)

theorem projected [Finite Z] {P : X × Z → Prop}
    (h : Pays (L.prod M) P c)
    (hu : ∀ x z z', P (x, z) → P (x, z') → z = z') :
    Pays L (fun x => ∃ z, P (x, z)) c := by
  let := Fintype.ofFinite Z
  exact h.tp.contract.congr fun x => (ind_exists (hu x)).symm

end Pays

namespace CanRoute

theorem mono (h : CanRoute L P r M Q c) (hc : c ≤ c') :
    CanRoute L P r M Q c' := by
  obtain ⟨ok, hk⟩ := h
  exact ⟨ok, { hk with tp := hk.tp.mono hc }⟩

/-- Parallel composition. -/
theorem pi {I : Type} [Fintype I] {X Z : I → Type}
    [∀ i, Finite (X i)] [∀ i, Finite (Z i)]
    {L : ∀ i, Layout Plane (X i)} {M : ∀ i, Layout Plane (Z i)}
    {P : ∀ i, X i → Prop} {r : ∀ i, X i → X i → Prop} {Q : ∀ i, Z i → Prop}
    {c : I → ℝ}
    (h : ∀ i, CanRoute (L i) (P i) (r i) (M i) (Q i) (c i)) :
    CanRoute (Layout.pi L)
      (fun x => ∀ i, P i (x i)) (fun x y => ∀ i, r i (x i) (y i))
      (Layout.pi M) (fun z => ∀ i, Q i (z i)) (∑ i, c i) := by
  choose ok hk using h
  refine ⟨fun p => ∀ i, ok i (p.1 i, p.2 i), ?_, ?_, ?_⟩
  · apply Pays.tp
    apply Pays.all
    intro i
    exact (hk i).tp.pull fun _ _ _ hp => ⟨hp.1 i, hp.2 i⟩
  · intro z
    constructor
    · intro hz
      choose x hx hzx using fun i => (hk i).support _ |>.mp (hz i)
      exact ⟨x, hx, hzx⟩
    · rintro ⟨x, hx, hzx⟩ i
      exact ((hk i).support _).mpr ⟨x i, hx i, hzx i⟩
  · intro z x x' hx hx' hxx'
    exact funext fun i => (hk i).sep (z i) (hx i) (hx' i) (hxx' i)

/-- With equivalence on the input side. -/
theorem reindex [Finite X] [Finite Z] (h : CanRoute L P r M Q c)
    (e : X' ≃ X) (g : Z' → Z)
    (hL : L'.Local L e) (hM : M'.Local M g)
    (hP : ∀ x, P' x ↔ P (e x))
    (hr : ∀ x y, r' x y → r (e x) (e y)) (hQ : ∀ z, Q' z ↔ Q (g z)) :
    CanRoute L' P' r' M' Q' c :=
  h.pull e g e.injective hL hM hP (fun x _ => e.surjective x) hr hQ

variable {A : Type} {N : Layout Plane A}

/-- A routing protocol via an additive system of constraints.

Think of `X` as observations of input legs, `Z` the output legs,
`A` all auxiliary legs. On ideal inputs this system must realize
the desired output relation. Further require the homogeneous
problem (ideal input, zero output) to have trivial kernel.
-/
theorem additive [Finite X] [Finite Z] [Finite A]
    [AddGroup X] [AddGroup Z] [AddGroup A]
    (S : (X × Z) × A → Prop)
    (hp : Pays ((L.prod M).prod N) S c)
    (hsub : ∀ u v, S u → S v → S (u - v))
    (hsound : ∀ x z a, P x → S ((x, z), a) → Q z)
    (hcomplete : ∀ z, Q z → ∃ x a, P x ∧ S ((x, z), a))
    (hker : ∀ x a, P x → S ((x, 0), a) → x = 0 ∧ a = 0)
    (hp₀ : P 0) (hr : ∀ x y, r x y → P (x - y)) :
    CanRoute L P r M Q c := by
  have un (z x y a b) (hx : S ((x, z), a)) (hy : S ((y, z), b)) (hxy : P (x - y)) :
      x = y ∧ a = b := by
    have hk : S ((x - y, z - z), a - b) := hsub _ _ hx hy
    rw [sub_self] at hk
    obtain ⟨h₁, h₂⟩ := hker _ _ hxy hk
    exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩
  refine ⟨fun p => ∃ a, S (p, a), ?_, ?_, ?_⟩
  · apply Pays.tp
    exact hp.projected fun _ _ _ ha hb => (un _ _ _ _ _ ha hb (by simpa)).2
  · intro z
    constructor
    · intro hz
      obtain ⟨x, a, hx, ha⟩ := hcomplete z hz
      exact ⟨x, hx, a, ha⟩
    · rintro ⟨x, hx, a, ha⟩
      exact hsound x z a hx ha
  · rintro z x y ⟨a, ha⟩ ⟨b, hb⟩ hxy
    exact (un z x y a b ha hb (hr x y hxy)).1

end CanRoute

namespace Amplifier

variable {Y : X → ℂ} {w ε : ℝ} {R : ℕ} {W : Wires Plane}

/-- Parallel repetition of a route. -/
theorem pow_route [Finite X] (a : Amplifier L Y r w W ε R) (n : ℕ) :
    CanRoute (Layout.pi fun u => (L.pow n).map (a.place u))
      (fun x => ∀ u, tpow Y n (x u) ≠ 0)
      (fun x y => ∀ u k, r (x u k) (y u k))
      (Layout.pi fun _ : Fin n × a.H => W.layout)
      (fun z => ∀ h, W.tensor ℂ (z h) ≠ 0)
      (n * ((W.cost - w + ε) * Fintype.card a.H)) := by
  let e : (a.U → Fin n → X) ≃ (Fin n → a.U → X) :=
    ⟨fun x k u => x u k, fun x u k => x k u, fun _ => rfl, fun _ => rfl⟩
  have h := CanRoute.pi fun _ : Fin n => a.route
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  apply h.reindex e (fun z k h => z (k, h))
  · exact fun _ _ _ hx k u _ he => hx u _ he k
  · exact fun _ _ _ hz k h => hz (k, h)
  · intro x
    simp only [tpow, tpi_ne_zero]
    exact forall_comm
  · exact fun _ _ hxy k u => hxy u k
  · intro z
    simp only [Prod.forall]

end Amplifier
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Table
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Two-error bookkeeping: tables with split budgets

A table giving an exact tensor expansion carries two filtrations,
on rows and columns respectively:

* The row sums can have a small archimedean norm (we do **not**
  need this entry-by-entry in the row).
* Every entry can have a divisibility guarantee.

In powers we first discard rows of large archimedean exponent (small
in the whole row), then entries of large divisibility exponent. To
make this useful we want all the remaining entries cheap, which is
most cleanly maintained using a price bound affine in the two exponents.

`Table.discount` turns such estimates for a single block into a
`BlockDiscount`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {ι : Type}

/-! ## Divisibility with signed exponents -/

namespace DivBy

variable {z w : ℂ} {d e : ℤ}

theorem zero (d : ℤ) : DivBy 0 d :=
  ⟨0, by simp⟩

theorem one : DivBy 1 0 :=
  ⟨1, by simp⟩

theorem neg (hz : DivBy z d) : DivBy (-z) d := by
  obtain ⟨c, rfl⟩ := hz
  exact ⟨-c, by rw [Int.cast_neg, mul_neg]⟩

theorem add (hz : DivBy z d) (hw : DivBy w d) : DivBy (z + w) d := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b + c, by rw [Int.cast_add, mul_add]⟩

theorem mul (hz : DivBy z d) (hw : DivBy w e) : DivBy (z * w) (d + e) := by
  obtain ⟨b, rfl⟩ := hz
  obtain ⟨c, rfl⟩ := hw
  exact ⟨b * c, by rw [zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), Int.cast_mul]; ring⟩

theorem mono (hz : DivBy z d) (he : e ≤ d) : DivBy z e := by
  let n := (d - e).toNat
  have ed : d = e + n := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr he), add_sub_cancel]
  obtain ⟨c, rfl⟩ := hz
  refine ⟨2 ^ n * c, ?_⟩
  rw [ed, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_natCast, mul_assoc]
  simp

theorem sum {s : Finset ι} {f : ι → ℂ} (hf : ∀ i ∈ s, DivBy (f i) d) :
    DivBy (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero d
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

theorem prod {s : Finset ι} {f : ι → ℂ} {g : ι → ℤ}
    (hf : ∀ i ∈ s, DivBy (f i) (g i)) :
    DivBy (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mul (hf i (Finset.mem_insert_self ..))
      (ih fun _ hj => hf _ (Finset.mem_insert_of_mem hj))

end DivBy

/-! ## Table powers -/

namespace Table

variable {I J X K : Type}

theorem Divisible.power {T : Table I J X} (h : T.Divisible)
    (K : Type) [Fintype K] : (T.power K).Divisible :=
  fun _ _ _ => DivBy.prod fun _ _ => h _ _ _

section
variable [Fintype K] [DecidableEq K] [Fintype J]

theorem power_row (T : Table I J X) (i : K → I) (x : K → X) :
    (T.power K).row i x = ∏ k, T.row (i k) (x k) :=
  (Fintype.prod_sum fun k j => T.z (i k) j (x k)).symm

theorem power_total [Fintype I] (T : Table I J X) (x : K → X) :
    (T.power K).total x = ∏ k, T.total (x k) := by
  simp_rw [total, power_row]
  exact (Fintype.prod_sum fun k i => T.row i (x k)).symm

theorem Arch.power {T : Table I J X} (h : T.Arch) :
    (T.power K).Arch := by
  intro i x
  rw [power_row, norm_prod]
  simp only [Table.power, ← Finset.sum_neg_distrib,
    Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => h _ _

end

variable [Fintype I] [Fintype J]

/-- Two-stage trimming. Keep the rectangle of rows with exponent at
most precision + row-count budget, columns with exponent at most
precision. -/
theorem trim (T : Table I J X) (hA : T.Arch) (hD : T.Divisible)
    (p : ℕ) (b : ℝ) (hb : (Fintype.card I : ℝ) ≤ (2 : ℝ) ^ b) :
    ∃ s : Finset (I × J), (∀ t ∈ s, T.a t.1 ≤ (p : ℝ) + b ∧ T.d t.2 ≤ p) ∧
      ∀ x, ∃ c : ℤ,
        ‖T.total x - (∑ t ∈ s, T.z t.1 t.2 x) - (2 : ℂ) ^ p * c‖ ≤
          ((2 : ℝ) ^ p)⁻¹ := by
  classical
  let R := Finset.univ.filter fun i => T.a i ≤ (p : ℝ) + b
  let C := Finset.univ.filter fun j => T.d j ≤ p
  refine ⟨R ×ˢ C, ?_, ?_⟩
  · simp [R, C]
  intro x
  have hdiv : DivBy (∑ i ∈ R, ∑ j ∈ Cᶜ, T.z i j x) p := by
    apply DivBy.sum
    intro i _
    apply DivBy.sum
    intro j hj
    exact (hD i j x).mono (le_of_lt (by simpa [C] using hj))
  obtain ⟨c, hc⟩ := hdiv
  rw [zpow_natCast] at hc
  refine ⟨c, ?_⟩
  -- Subtracting the rectangle and the expensive columns
  -- leaves precisely the rows with high archimedean exponent.
  rw [← hc, Finset.sum_product, sub_sub, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_sum_compl]
  change ‖(∑ i, T.row i x) - ∑ i ∈ R, T.row i x‖ ≤ _
  rw [← Finset.sum_compl_add_sum R, add_sub_cancel_right]
  let r := (2 : ℝ) ^ (-((p : ℝ) + b))
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  calc
    _ ≤ ∑ i ∈ Rᶜ, ‖T.row i x‖ := norm_sum_le _ _
    _ ≤ Rᶜ.card • r := by
      apply Finset.sum_le_card_nsmul
      intro i hi
      apply (hA i x).trans
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact neg_le_neg (le_of_lt (by simpa [R] using hi))
    _ ≤ (2 : ℝ) ^ b * r := by
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hb) hr
      exact_mod_cast Finset.card_le_univ _
    _ = _ := by
      dsimp [r]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show b + (-((p : ℝ) + b)) = -(p : ℝ) by ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]

end Table

namespace Table

variable {I J X : Type}

theorem price_sum {K : Type} [Fintype K] (T : Table I J X)
    (c α β : ℝ) (i : K → I) (j : K → J) :
    ∑ k, T.price c α β (i k) (j k) =
      (T.power K).price (Fintype.card K * c) α β i j := by
  simp [price, Finset.sum_add_distrib, ← Finset.mul_sum, power]

variable [Fintype I] [Fintype J]

private theorem card_rows_power [Nonempty J] (r : ℝ)
    (hc : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ r) (n : ℕ) :
    (Fintype.card (Fin n → I) : ℝ) ≤ (2 : ℝ) ^ (r * n) := by
  have hI : Fintype.card I ≤ Fintype.card (I × J) := by
    obtain ⟨j⟩ := (inferInstance : Nonempty J)
    exact Fintype.card_le_of_injective (fun i => (i, j)) (fun _ _ => congrArg Prod.fst)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.rpow_mul_natCast (by norm_num)]
  exact pow_le_pow_left₀ (by positivity) ((Nat.cast_le.mpr hI).trans hc) n

variable {H : Type} [Fintype H] [Nonempty H]
variable [Nonempty I] [Nonempty J]

/-- Sufficient estimates to turn a table expansion into
a block discount. The price inequality is tested just once,
by substituting precision (and row entropy) as exponents. -/
theorem discount {W : Wires Plane} {δ η c α β : ℝ} {p : ℕ}
    (T : Table I J (H → W.Index))
    (htotal : ∀ x, T.total x = ∏ h, W.tensor ℂ (x h))
    (hA : T.Arch) (hD : T.Divisible)
    (hprice : T.Priced (Layout.pi fun _ => W.layout) c α β)
    (hcard : (Fintype.card (I × J) : ℝ) ≤ (2 : ℝ) ^ (η * Fintype.card H))
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hbudget : c + (α * (p + η) + β * p) * Fintype.card H ≤
      (W.cost - δ) * Fintype.card H) :
    Nonempty (BlockDiscount W δ p η) := by
  refine ⟨{
    H := H
    I := I × J
    card_le := hcard
    z := fun t => T.z t.1 t.2
    price := fun t => T.price c α β t.1 t.2
    tp := fun t => hprice t.1 t.2
    expansion := ?_
  }⟩
  intro k
  let N := Fintype.card H
  let P := T.power (Fin k)
  obtain ⟨s, hs, hx⟩ := P.trim hA.power (hD.power _)
    (p * k * N) (η * N * k) (card_rows_power _ hcard k)
  -- Zip row-column pairs into the alphabet I × J.
  let e := (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => I) (fun _ => J)).symm
  refine ⟨s.map e.toEmbedding, ?_, ?_⟩
  · intro f hf
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hf
    change ∑ l, T.price c α β (t.1 l) (t.2 l) ≤ (W.cost - δ) * k * N
    rw [price_sum, Fintype.card_fin]
    obtain ⟨ha, hd⟩ := hs t ht
    have hd' : (P.d t.2 : ℝ) ≤ (p : ℝ) * k * N := by exact_mod_cast hd
    rw [Nat.cast_mul, Nat.cast_mul] at ha
    calc
      _ ≤ (k : ℝ) * c + α * ((p : ℝ) * k * N + η * N * k) + β * ((p : ℝ) * k * N) :=
        add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hα))
          (mul_le_mul_of_nonneg_left hd' hβ)
      _ = (k : ℝ) * (c + (α * (p + η) + β * p) * N) := by ring
      _ ≤ (k : ℝ) * ((W.cost - δ) * N) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ = _ := by ring
  · intro x
    have ex : P.total x = ∏ i, ∏ h, W.tensor ℂ (x i h) := by
      rw [power_total]
      simp_rw [htotal]
    obtain ⟨d, hd⟩ := hx x
    refine ⟨d, ?_⟩
    rw [← ex, Finset.sum_map]
    exact hd

end Table
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_TablePush
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.At.lift_coord _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.coord_eq_iff _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquivOn_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.legEquiv_apply _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_atom _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_id _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_pi _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.map_prod _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_comap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_map _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pushing tables through routing kernels

The delicate point is control of the archimedean error.
Before routing, we ask that each row sum satisfy a stronger,
ℓ¹-like bound. The index can be grouped in fibers of confusable
inputs, with a norm majorant for each fiber; then the ℓ¹ cost is
only charged over fibers. This hypothesis is preserved in powers,
and suffices for a pointwise bound after routing.

We also construct the small input table for the robust price proof
and verify these estimates (except for price, treated separately).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Table

variable {I J X Z : Type}

section

variable [Fintype J] {T : Table I J X} {r : X → X → Prop}

theorem Controlled.power (h : T.Controlled r)
    (K : Type) [Fintype K] [DecidableEq K] :
    (T.power K).Controlled (fun x y => ∀ k, r (x k) (y k)) := by
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  refine ⟨K → C, inferInstance, fun x k => code (x k),
    fun i c => ∏ k, w (i k) (c k), ?_, ?_, ?_, ?_⟩
  · exact fun _ _ he k => hcode _ _ (congrFun he k)
  · exact fun _ _ => Finset.prod_nonneg fun _ _ => hnonneg _ _
  · intro i x
    rw [power_row, norm_prod]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hnorm _ _
  · intro i
    rw [← Fintype.prod_sum fun k c => w (i k) c]
    simp only [Table.power, ← Finset.sum_neg_distrib,
      Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact Finset.prod_le_prod
      (fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _)
      fun _ _ => hsum _

theorem Controlled.norm_sum_le (h : T.Controlled r) (i : I) (s : Finset X)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, r x y → x = y) :
    ‖∑ x ∈ s, T.row i x‖ ≤ (2 : ℝ) ^ (-T.a i) := by
  classical
  obtain ⟨C, finC, code, w, hcode, hnonneg, hnorm, hsum⟩ := h
  calc
    _ ≤ ∑ x ∈ s, ‖T.row i x‖ := _root_.norm_sum_le _ _
    _ ≤ ∑ x ∈ s, w i (code x) := Finset.sum_le_sum fun _ _ => hnorm _ _
    _ = ∑ c ∈ s.image code, w i c := by
      rw [Finset.sum_image]
      exact fun _ hx _ hy he => hsep _ hx _ hy (hcode _ _ he)
    _ ≤ ∑ c, w i c :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) fun _ _ _ => hnonneg _ _
    _ ≤ _ := hsum i

end

section

variable [Fintype X]

variable {T : Table I J X}

theorem Divisible.push (h : T.Divisible) (ok : X × Z → Prop) :
    (T.push ok).Divisible := by
  intro i j y
  apply DivBy.sum
  intro x _
  by_cases e : ok (x, y)
  · rw [ind_of_true e, mul_one]
    exact h i j x
  · rw [ind_of_false e, mul_zero]
    exact DivBy.zero _

variable [Fintype J]

theorem push_row (T : Table I J X) (ok : X × Z → Prop) (i : I) (y : Z) :
    (T.push ok).row i y = ∑ x, T.row i x * ind (ok (x, y)) := by
  simp only [row, push, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem push_total [Fintype I] (T : Table I J X) (ok : X × Z → Prop) (y : Z) :
    (T.push ok).total y = ∑ x, T.total x * ind (ok (x, y)) := by
  simp only [total, push_row, Finset.sum_mul]
  rw [Finset.sum_comm]

variable {L : Layout Plane X} {P : X → Prop} {r : X → X → Prop}
  {M : Layout Plane Z} {Q : Z → Prop} {c : ℝ} {ok : X × Z → Prop}

theorem Controlled.push_arch (h : T.Controlled r)
    (hk : IsRoute L P r M Q c ok) :
    (T.push ok).Arch := by
  classical
  intro i y
  rw [push_row]
  let s := Finset.univ.filter fun x => ok (x, y)
  have e : ∑ x, T.row i x * ind (ok (x, y)) = ∑ x ∈ s, T.row i x := by
    simp [ind, s, Finset.sum_filter]
  rw [e]
  apply h.norm_sum_le
  exact fun _ hx _ hx' =>
    hk.sep y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx').2

theorem push_total_route [Fintype I]
    (hT : ∀ x, T.total x = ind (P x))
    (hk : IsRoute L P r M Q c ok) (hr : ∀ x y, P x → P y → r x y)
    (z : Z) :
    (T.push ok).total z = ind (Q z) := by
  rw [push_total, hk.support z, ind_exists]
  · simp_rw [ind_and, hT]
  · exact fun _ _ hx hy => hk.sep z hx.2 hy.2 (hr _ _ hx.1 hy.1)

end

/-! ## The input table

Suppose the zero-one tensor `Y` differs from `Z + D` by ℓ¹ norm
at most `2 ^ (-n)`. We split `Y` using the displayed table:

| row | 0 | 1 | 2 |
|---|---|---|---|
| unmarked | 0 | Z | D |
| marked | Y | -Z | -D |

The marked row sum is very small. For the unmarked row we exploit
that it is very close to the ideal support.
-/

section

variable (Y Z D : X → ℂ) (n : ℕ) (b d : ℤ)

theorem splitTable_marked (x : X) :
    (splitTable Y Z D n b d).row true x = Y x - Z x - D x := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change Y x + (-D x + -Z x) = _
  ring

theorem splitTable_unmarked (x : X) :
    (splitTable Y Z D n b d).row false x = Y x - (Y x - Z x - D x) := by
  rw [row, Fintype.sum_option, Fintype.sum_bool]
  change 0 + (D x + Z x) = _
  ring

theorem splitTable_total (x : X) :
    (splitTable Y Z D n b d).total x = Y x := by
  rw [total, Fintype.sum_bool, splitTable_marked, splitTable_unmarked]
  ring

theorem splitTable_divisible (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (hZ : ∀ x, DivBy (Z x) b) (hD : ∀ x, DivBy (D x) d) :
    (splitTable Y Z D n b d).Divisible := by
  rintro (_ | _) (_ | (_ | _)) x
  · exact DivBy.zero _
  · exact hZ _
  · exact hD _
  · change DivBy (Y x) 0
    rcases hY x with e | e
    · rw [e]; exact DivBy.zero _
    · rw [e]; exact DivBy.one
  · exact (hZ x).neg
  · exact (hD x).neg

theorem splitTable_controlled [Fintype X]
    (hY : ∀ x, Y x = 0 ∨ Y x = 1)
    (herr : ∑ x, ‖Y x - Z x - D x‖ ≤ ((2 : ℝ) ^ n)⁻¹) :
    (splitTable Y Z D n b d).Controlled (Confusable fun x => Y x ≠ 0) := by
  classical
  let δ := ((2 : ℝ) ^ n)⁻¹
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hδ' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  let E := fun x => Y x - Z x - D x
  change ∑ x, ‖E x‖ ≤ δ at herr
  have hE (x : X) : ‖E x‖ ≤ δ := le_trans
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ x)) herr
  -- Collect the ideal support in a single fiber, leave all
  -- other fibers as singletons.
  let code (x : X) := if Y x = 0 then some x else none
  let weight (mark : Bool) : Option X → ℝ :=
    fun c => Option.elim c (if mark then δ else 1 + δ) (fun x => ‖E x‖)
  refine ⟨Option X, inferInstance, code, weight, ?_, ?_, ?_, ?_⟩
  · intro x y he
    by_cases hx : Y x = 0 <;> by_cases hy : Y y = 0 <;> simp [code, hx, hy] at he
    · exact .inl he
    · exact .inr ⟨hx, hy⟩
  · intro mark c
    cases c with
    | some _ => exact norm_nonneg _
    | none =>
      cases mark
      · exact add_nonneg zero_le_one hδ
      · exact hδ
  · intro mark x
    cases mark
    · rw [splitTable_unmarked]
      change ‖Y x - E x‖ ≤ _
      dsimp only [code]
      split
      next hx =>
        rw [hx, zero_sub, norm_neg]
        exact le_rfl
      next hx =>
        apply (norm_sub_le _ _).trans
        rw [(hY x).resolve_left hx, norm_one]
        exact add_le_add le_rfl (hE x)
    · rw [splitTable_marked]
      dsimp only [code]
      split
      · exact le_rfl
      · exact hE x
  · intro mark
    rw [Fintype.sum_option]
    cases mark
    · change 1 + δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-(-2 : ℝ))
      norm_num
      linarith only [herr, hδ']
    · change δ + ∑ x, ‖E x‖ ≤ (2 : ℝ) ^ (-((n : ℝ) - 2))
      rw [show -((n : ℝ) - 2) = 2 + -(n : ℝ) by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg (by norm_num),
        Real.rpow_natCast]
      change _ ≤ (2 : ℝ) ^ (2 : ℝ) * δ
      norm_num
      linarith only [herr, hδ]

end

end OAI.NumberTheory.Transcendence.Tensor.Robust.Table
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_AmplifyPrice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Amplifying the price saving

Here we use the geometric amplifier as a black box. We deduce that,
if the block obstruction is valid, the discounted modular
approximations are impossible.

The price bound we track is affine-linear in the two error exponents of
the table. The coefficients are scaled down in the packing, so we can
allow arbitrarily large precision in the final block problem by choosing
a sufficiently large amplification ratio. Meanwhile, the number of terms
in the table-expansion for a block is controlled by taking a sufficiently
large initial tensor power (where we feed in the hypothesis).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {I J X Z : Type}
variable {L : Layout Plane X} {M : Layout Plane Z}
variable {c α β : ℝ}

namespace Table

theorem Priced.map_power [Finite X] {T : Table I J X}
    (h : T.Priced L c α β)
    {U : Type} [Fintype U] (f : U → Plane → Plane) {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ u x y, dist (f u x) (f u y) = r * dist x y) :
    (T.power U).Priced (Layout.pi fun u => L.map (f u))
      (r * (Fintype.card U * c)) (r * α) (r * β) := by
  intro i j
  refine (TP.tpi (fun u =>
    (h (i u) (j u)).map (f u) hr (fun x y => (hf u x y).le))).mono ?_
  rw [← Finset.mul_sum, price_sum]
  unfold price
  exact le_of_eq (by ring)

theorem Priced.push [Fintype X] [Finite Z] {T : Table I J X}
    (h : T.Priced L c α β)
    {ok : X × Z → Prop} {d : ℝ} (hk : Pays (L.prod M) ok d) :
    (T.push ok).Priced M (c + d) α β := by
  intro i j
  have hs : (M.prod L).Local (L.prod M) Prod.swap :=
    fun _ _ _ he => ⟨he.2, he.1⟩
  refine (((h i j).pull (M.local_snd L)).mul (hk.pull hs).tp).contract.mono ?_
  change T.price c α β i j + d ≤ T.price (c + d) α β i j
  unfold price
  exact le_of_eq (by ring)

theorem splitTable_priced [Finite X] {Y Z D : X → ℂ}
    {w g h : ℝ} {n u v : ℕ}
    (hY : TP L Y (w * n)) (hZ : TP L Z ((w - g) * n))
    (hD : TP L D ((w + h) * n))
    (hα : 0 ≤ α) (hg : g = α + β * u) (hh : h = β * v - α) :
    (splitTable Y Z D n (-↑(u * n)) (v * n)).Priced L
      ((w - α) * n + 2 * α) α β := by
  have neg {T : X → ℂ} {p : ℝ} (hT : TP L T p) : TP L (-T) p := by
    simpa using hT.smul (-1)
  have := mul_nonneg hα (Nat.cast_nonneg (α := ℝ) n)
  subst g
  subst h
  rintro (_|_) (_|(_|_)) <;>
    simp only [price, splitTable] <;> push_cast
  · exact TP.zero L _
  · exact hZ.mono (le_of_eq (by ring))
  · exact hD.mono (le_of_eq (by ring))
  · exact hY.mono (le_of_eq (by ring))
  · exact (neg hZ).mono (by linarith only [this])
  · exact (neg hD).mono (by linarith only [this])

theorem Priced.mono {T : Table I J X} (h : T.Priced L c α β)
    {c' : ℝ} (hc : c ≤ c') : T.Priced L c' α β :=
  fun i j => (h i j).mono <| by unfold price; gcongr

/-! ## Surviving the push

A table survives if its row estimates are strong enough to give
row estimates after pushing through a route. We allow transforming
the table depending on the route and a modest loss on the estimates
(to be absorbed by the amplification ratio).

There will be two versions:

* ℓ¹-error with the minimal confusability relation (below)
* Frobenius error with support cosets and random transformations
  (later file)

All price and two-error bookkeeping is common.
-/

variable [Fintype I] [Fintype J]

variable [Fintype X] {T : Table I J X} {r : X → X → Prop} {P : X → Prop}

theorem Plan.power (h : T.Plan L P c α β)
    {U : Type} [Fintype U] [DecidableEq U] (f : U → Plane → Plane) {s : ℝ}
    (hs : 0 ≤ s) (hf : ∀ u x y, dist (f u x) (f u y) = s * dist x y) :
    (T.power U).Plan (Layout.pi fun u => L.map (f u)) (fun x => ∀ u, P (x u))
      (s * (Fintype.card U * c)) (s * α) (s * β) where
  total x := by simp_rw [power_total, h.total, ind_forall]
  divisible := h.divisible.power _
  priced := h.priced.map_power f hs hf

theorem Plan.push (h : T.Plan L P c α β) (hs : T.Survives L P r)
    [Fintype Z] [Nonempty Z] {Q d} (hk : CanRoute L P r M Q d)
    (hr : ∀ x y, P x → P y → r x y) :
    ∃ A : Table I J Z, A.Arch ∧ A.Plan M Q (c + d + α * (bits I + bits Z)) α β := by
  obtain ⟨ok, hok⟩ := hk
  obtain ⟨S, hp, hrow⟩ := hs hok h
  let A := { S.push ok with a := fun i => S.a i - (bits I + bits Z) }
  refine ⟨A, ?_, push_total_route hp.total hok hr, hp.divisible.push _, ?_⟩
  · intro i z
    simpa only [row, A, sub_eq_add_neg, neg_add, neg_neg] using hrow i z
  · intro i j
    refine ((hp.priced.push hok.tp) i j).mono ?_
    simp only [price, A, Table.push]
    exact le_of_eq (by ring)

theorem Controlled.ready (h : T.Controlled r) : T.Ready L P r := by
  intro U _ _ _ Z _ _ _ _ _ _ hk _ _ _ hp
  exact ⟨_, hp, fun i z =>
    ((h.power U).push_arch hk i z).trans <| Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right (add_nonneg (bits_nonneg _) (bits_nonneg _)))⟩

end Table

open Filter

private theorem target_ind {Y : X → ℂ} {w : ℝ}
    (hY : IsTarget L Y w) (x : X) :
    ind (Y x ≠ 0) = Y x := by
  rcases hY.zero_or_one x with e|e <;> simp [e]

variable [BlockObstruction]

/-- For nonnegative error prices and any finite table shape,
a ready expansion cannot have a strict saving.
Here “saving” refers just to the base term in the affine price
bound; there is no restriction on the size of the coefficients. -/
theorem forbid_tile_table (I J : Type) [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J]
    {Y : X → ℂ} {w : ℝ} [Fintype X] {r : X → X → Prop}
    (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ T : Table I J (Fin n → X),
      T.Ready (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) →
      ¬ T.Plan (L.pow n) (fun x => tpow Y n x ≠ 0) ((w - 3 * δ) * n) α β := by
  classical
  obtain ⟨W, hW⟩ := h hδ
  -- Pick forbidden block parameters
  obtain ⟨p, η, hη, hno⟩ : ∃ p η, 0 < η ∧ ¬ Nonempty (BlockDiscount W δ p η) := by
    by_contra! h
    apply BlockObstruction.forbid W δ hδ
    exact h
  have large (C s : ℝ) (hs : 0 < s) : ∀ᶠ n : ℕ in atTop, C ≤ n * s := by
    obtain ⟨k, hk⟩ := exists_nat_gt (C / s)
    filter_upwards [eventually_ge_atTop k] with n hn
    exact (div_le_iff₀ hs).mp (hk.le.trans (by exact_mod_cast hn))
  -- Ratio large enough to pay for precision and losses
  obtain ⟨R, ⟨a⟩, hR, hb⟩ := (hW.and ((eventually_gt_atTop 0).and
    (large (α * (p + 2 * η + bits W.Index) + β * p) δ hδ))).exists
  have hR' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hcopies : 0 < Fintype.card a.H := Fintype.card_pos
  -- Power large enough for entropy
  filter_upwards [eventually_gt_atTop 0, large
      (bits ((a.U → I) × (a.U → J))) (η * Fintype.card a.H) (by positivity)]
    with n hn hsize
  intro T hready hplan
  have : NeZero n := ⟨hn.ne'⟩
  let := Fintype.ofFinite W.Index
  -- Expansion on the wires: take powers on tiles, then push
  have hp := hplan.power a.place (by positivity) a.scale
  obtain ⟨A, ha, ht⟩ := hp.push (hready _ _) (a.pow_route n)
    (fun _ _ hx hy u i => hr _ _ (tpi_ne_zero.mp (hx u) i) (tpi_ne_zero.mp (hy u) i))
  apply hno
  refine A.discount ?_ ha ht.divisible ht.priced ?_ (by positivity) (by positivity) ?_
  · intro z
    rw [ht.total, ind_forall]
    exact Finset.prod_congr rfl fun _ _ => target_ind W.isTarget _
  · rw [← bits_le_iff, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact hsize.trans (le_of_eq (by ring))
  · -- Saving survives. Log of row count bounded by log of table size.
    rw [bits_fun _ W.Index, Nat.card_eq_fintype_card, a.card, Fintype.card_prod, Fintype.card_fin]
    simp only [Nat.cast_mul]
    rw [mul_assoc (R : ℝ), inv_mul_cancel_left₀ hR'.ne']
    rw [bits_prod] at hsize
    have he := (inv_mul_le_iff₀ hR').mpr hb
    have hi := (le_add_of_nonneg_right (bits_nonneg (a.U → J))).trans hsize
    apply (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hi le_rfl) (by positivity))) le_rfl).trans
    linear_combination ((n : ℝ) * (Fintype.card a.H : ℝ)) * he

omit [BlockObstruction] in
private theorem slope {g h u v : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h) (hu : 0 ≤ u) (hgap : u * h < v * g) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ g = α + β * u ∧ h = β * v - α := by
  have hv : 0 < v := pos_of_mul_pos_left
    ((mul_nonneg hu hh).trans_lt hgap) hg.le
  refine ⟨(v * g - u * h) / (u + v), (g + h) / (u + v),
    div_pos (sub_pos.mpr hgap) (by positivity), by positivity, ?_, ?_⟩ <;>
    field_simp <;> ring


/-- Modular approximations with a saving force failure to be
ready (we use different error notions guaranteeing readiness
in different contexts). -/
theorem not_ready_of_discount [Fintype X]
    {Y : X → ℂ} {w : ℝ} (hY : IsTarget L Y w) (htp : TP L Y w)
    {r : X → X → Prop} (h : Amplifies L Y r w)
    (hr : ∀ x y, Y x ≠ 0 → Y y ≠ 0 → r x y)
    {u v : ℕ} {g h' : ℝ}
    (hg : 0 < g) (hh : 0 ≤ h') (hgap : u * h' < v * g) :
    ∀ᶠ n : ℕ in atTop, ∀ Z D,
      TP (L.pow n) Z ((w - g) * n) →
      TP (L.pow n) D ((w + h') * n) →
      (∀ x, DivBy (Z x) (-↑(u * n))) →
      (∀ x, DivBy (D x) (v * n)) →
      ¬ (Table.splitTable (tpow Y n) Z D n (-↑(u * n)) (v * n)).Ready
        (L.pow n) (fun x => tpow Y n x ≠ 0) (fun x y => ∀ i, r (x i) (y i)) := by
  obtain ⟨a, b, ha, hb, hlow, hhigh⟩ := slope hg hh (by positivity) hgap
  filter_upwards [eventually_ge_atTop 8,
    forbid_tile_table Bool (Option Bool) h hr ha.le hb
      (show 0 < a / 4 by positivity)] with n hn hno
  intro Z D hZ hD hdZ hdD hready
  apply hno _ hready
  refine ⟨fun x => ?_, Table.splitTable_divisible _ _ _ _ _ _
    (hY.pow n).zero_or_one hdZ hdD, ?_⟩
  · rw [Table.splitTable_total, target_ind (hY.pow n)]
  · have hy := htp.tpow n
    rw [mul_comm] at hy
    apply (Table.splitTable_priced hy hZ hD ha.le hlow hhigh).mono
    have h8 : 8 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith only [mul_le_mul_of_nonneg_left h8 ha.le]

theorem robustPrice (ha : HasAmplifiers)
    (tp : ∀ {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w},
      IsTarget L Y w → TP L Y w) :
    RobustPrice := by
  constructor
  intro X _ L Y w hY u v g h hg hh hgap
  filter_upwards [not_ready_of_discount hY (tp hY) (ha hY)
    (fun _ _ hx hy => .inr ⟨hx, hy⟩) hg hh hgap] with n hno
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, herr⟩
  refine hno Z D hZ hD ?_ ?_ (Table.Controlled.ready ?_)
  · intro x
    obtain ⟨c, hc⟩ := hdZ x
    exact ⟨c, by rw [hc, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x
  · obtain ⟨C, fin, code, m, hc, hm⟩ := Table.splitTable_controlled _ _ _ _
      (-↑(u * n)) (v * n) (hY.pow n).zero_or_one herr
    refine ⟨C, fin, code, m, ?_, hm⟩
    intro x y he i
    rcases hc x y he with rfl | ⟨hx, hy⟩
    · exact .inl rfl
    · exact .inr ⟨tpi_ne_zero.mp hx i, tpi_ne_zero.mp hy i⟩

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

namespace Book
variable (b : Book)

namespace Representable

theorem pull {w : ℝ} (h : Representable M U w) (e : Embedding L T M U) :
    Representable L T w := by
  obtain ⟨b, rfl, ⟨d⟩⟩ := h
  exact ⟨b, rfl, ⟨e.trans d⟩⟩

theorem single (t : Label) : Representable t.layout t.tensor t.cost := by
  let a : Book := { I := Unit, lab := fun _ => t }
  refine ⟨a, by simp [cost, a], ⟨?_⟩⟩
  exact
    { f := fun x _ => x
      inj := fun _ _ h => congrFun h ()
      loc := fun _ _ _ h _ => h
      good := by simp [tensor_ne_zero, a]
      covers := fun y _ => ⟨y (), rfl⟩ }

theorem of_triple (a b c : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.triple a b c A) (triple A ℂ) (perim3 a b c * bits A) := by
  let := Fintype.ofFinite A
  have : NeZero (Fintype.card A) := ⟨Fintype.card_pos.ne'⟩
  let := (Fintype.equivFin A).addCommGroup
  exact single { A := A, x := a, y := b, z := c }

theorem of_wire (a b : Plane) (A : Type) [Finite A] [Nonempty A] :
    Representable (Layout.wire a b A) (wire A ℂ) (dist a b * bits A) := by
  have e : dist a b = perim3 a b b := by
    rw [perim3, dist_self, dist_comm b a]
    ring
  rw [e]
  apply (of_triple a b b A).pull
  refine
    { f := fun p => (p.1, p.2, p.2)
      inj := ?_
      loc := fun _ _ _ h => ⟨h.1, h.2, h.2⟩
      good := by simp [wire, triple]
      covers := ?_ }
  · simp [Function.Injective]
  · rintro ⟨x, y, z⟩ h
    simp [triple] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(_, _), rfl⟩

theorem pi {K : Type} [Fintype K] {X : K → Type}
    {L : ∀ k, Layout Plane (X k)} {T : ∀ k, X k → ℂ} {w : K → ℝ}
    (h : ∀ k, Representable (L k) (T k) (w k)) :
    Representable (Layout.pi L) (tpi T) (∑ k, w k) := by
  choose b hw he using h
  let e := fun k => (he k).some
  let a : Book := { I := Σ k, (b k).I, lab := fun i => (b i.1).lab i.2 }
  refine ⟨a, by simp [cost, a, hw, Fintype.sum_sigma], ⟨?_⟩⟩
  refine
    { f := fun x i => (e i.1).f (x i.1) i.2
      inj := ?_
      loc := fun s _ _ hx i => (e i.1).loc s (hx i.1) i.2
      good := ?_
      covers := ?_ }
  · intro x x' hh
    exact funext fun k => (e k).inj (funext fun j => congrFun hh ⟨k, j⟩)
  · intro x
    rw [tpi_ne_zero, tensor_ne_zero]
    constructor
    · intro hx i
      have hg := ((e i.1).good _).mp (hx i.1)
      exact ((b i.1).tensor_ne_zero _).mp hg i.2
    · intro hx k
      rw [(e k).good, tensor_ne_zero]
      exact fun j => hx ⟨k, j⟩
  · intro y hy
    rw [tensor_ne_zero] at hy
    choose x hx using fun k => (e k).covers (fun j => y ⟨k, j⟩)
      (((b k).tensor_ne_zero _).mpr fun j => hy ⟨k, j⟩)
    exact ⟨x, funext fun i => congrFun (hx i.1) i.2⟩

theorem prod {p q : ℝ} (hx : Representable L T p) (hy : Representable M U q) :
    Representable (L.prod M) (tmul T U) (p + q) := by
  let A : Bool → Type := Bool.rec X Y
  let B : ∀ i, Layout Plane (A i) := Bool.rec L M
  let S : ∀ i, A i → ℂ := Bool.rec T U
  let w : Bool → ℝ := Bool.rec p q
  have h : ∀ i, Representable (B i) (S i) (w i) := Bool.rec hx hy
  have e : p + q = ∑ i, w i := by simpa [w] using add_comm p q
  rw [e]
  apply (pi h).pull
  refine
    { f := fun x => Bool.rec x.1 x.2
      inj := fun _ _ he => Prod.ext (congrFun he false) (congrFun he true)
      loc := fun _ _ _ hh => Bool.rec hh.1 hh.2
      good := ?_
      covers := fun y _ => ⟨(y false, y true), by funext i; cases i <;> rfl⟩ }
  intro x
  rw [tmul_apply, mul_ne_zero_iff, tpi_ne_zero, Bool.forall_bool]

theorem of_target {w : ℝ} (h : IsTarget L T w) : Representable L T w := by
  induction h with
  | wire => exact of_wire ..
  | triple => exact of_triple ..
  | prod _ _ ix iy => exact ix.prod iy
  | pi _ ih => exact pi ih
  | reindex _ e he hT ih =>
    exact ih.pull
      { f := e
        inj := e.injective
        loc := fun s x y => (he s x y).mp
        good := fun _ => by rw [hT]
        covers := fun y _ => e.surjective y }

end Representable

theorem similar_of_confusable (x y : b.Index)
    (h : Confusable (fun z => b.tensor z ≠ 0) x y) : b.Similar x y := by
  rcases h with rfl | ⟨hx, hy⟩
  · simp [Similar]
  · exact b.diag.sub_mem hx hy

theorem sufficient
    (h : ∀ b : Book, Amplifies b.layout b.tensor b.Similar b.cost) :
    HasAmplifiers := by
  intro X L T w hY ε hε
  obtain ⟨b, rfl, ⟨e⟩⟩ := Representable.of_target hY
  obtain ⟨W, hW⟩ := h b hε
  refine ⟨W, ?_⟩
  filter_upwards [hW] with R ha
  exact ⟨ha.some.pull e b.similar_of_confusable⟩

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

theorem norm_offset_le {R i j : ℕ} (hR : 0 < R) (hi : i ≤ R) (hj : j ≤ R) :
    ‖t.offset R i j‖ ≤ ‖t.u‖ + ‖t.v‖ := by
  rw [offset, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity : 0 < (R : ℝ)), mul_add]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  gcongr

/-- Running slices in parallel. -/
theorem extract_slices {W : Wires Plane} {δ : ℝ}
    {U H S A B : Type} [Fintype H] [Fintype S] [Finite A] [Fintype B]
    (e : S × A ≃ U) (d : S × B ≃ H) {f : U → Plane → Plane}
    (h : ∀ s, t.Extract W δ (fun a => f (e (s, a))) B) :
    t.Extract W δ f H := by
  unfold Extract at *
  have hs := CanRoute.pi h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm] at hs
  rw [← Fintype.card_congr d, Fintype.card_prod, Nat.cast_mul]
  let p := (e.symm.arrowCongr (Equiv.refl t.Index)).trans (Equiv.curry ..)
  apply hs.reindex p (fun z s b => z (d (s, b)))
  · exact fun _ _ _ hx s a => hx (e (s, a))
  · exact fun _ _ _ hz s b => hz (d (s, b))
  · intro x
    rw [← e.forall_congr_right, Prod.forall]
    rfl
  · exact fun _ _ hx s a => hx (e (s, a))
  · intro z
    rw [← d.forall_congr_right, Prod.forall]

end Label

namespace Book

variable (b : Book)

theorem scale {R : ℕ} (u : b.Tiles R) (x y : Plane) :
    dist (b.place u x) (b.place u y) = (R : ℝ)⁻¹ * dist x y := by
  rw [place, place, dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity)]

open Filter

theorem packed_label [DecidableEq b.I] (i : b.I) (h : (b.lab i).HasGrid)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ W, ∀ᶠ R in atTop, (b.lab i).Extract W δ (b.place (R := R)) (b.Copies R) := by
  let J := {j // j ≠ i}
  let C := ∑ j : J, (‖(b.lab j.val).u‖ + ‖(b.lab j.val).v‖)
  obtain ⟨W, hW⟩ := h δ hδ C (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨W, ?_⟩
  filter_upwards [hW, eventually_gt_atTop 0] with R hslice hR
  let V := J → Cell R
  let S := V × Fin R
  let cut := Equiv.piSplitAt i (fun _ => Cell R)
  let join : V × Cell R ≃ b.Copies R := (Equiv.prodComm ..).trans cut.symm
  let e : S × Cell R ≃ b.Tiles R :=
    (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
      ((Equiv.prodAssoc ..).trans (Equiv.prodCongr (Equiv.refl _) join))
  let d : S × Fin R ≃ b.Copies R := (Equiv.prodAssoc ..).trans join
  apply Label.extract_slices _ e d
  intro s
  let o := ∑ j : J, (b.lab j.val).offset R (s.1 j).1 (s.1 j).2
  have ho : (fun c => b.place (e (s, c))) = (b.lab i).place o := by
    funext c z
    have hc : cut (e (s, c)).2 = (c, s.1) := cut.apply_symm_apply _
    have hi : (e (s, c)).2 i = c := congrArg Prod.fst hc
    rw [place, Fintype.sum_eq_add_sum_subtype_ne _ i, Label.place, hi]
    congr 2
    apply Finset.sum_congr rfl
    intro j _
    have hj : (e (s, c)).2 j.val = s.1 j := congrFun (congrArg Prod.snd hc) j
    rw [hj]
  rw [ho]
  apply hslice
  exact (norm_sum_le ..).trans (Finset.sum_le_sum fun j _ =>
    Label.norm_offset_le _ hR (s.1 j).1.isLt.le (s.1 j).2.isLt.le)

theorem bundle_cost (W : b.I → Wires Plane) :
    (b.bundle W).cost = ∑ i, (W i).cost := by
  exact Fintype.sum_sigma' (fun i e => dist ((W i).src e) ((W i).dst e) * bits ((W i).alphabet e))

theorem bundle_good (W : b.I → Wires Plane) (z : (b.bundle W).Index) :
    (b.bundle W).tensor ℂ z ≠ 0 ↔
      ∀ i, (W i).tensor ℂ (fun e => z ⟨i, e⟩) ≠ 0 := by
  constructor
  · intro h i
    apply tpi_ne_zero.mpr
    intro e
    exact tpi_ne_zero.mp h ⟨i,e⟩
  · intro h
    apply tpi_ne_zero.mpr
    rintro ⟨i,e⟩
    exact tpi_ne_zero.mp (h i) e

theorem combine [DecidableEq b.I] (W : b.I → Wires Plane) (R : ℕ) [NeZero R]
    {ε δ : ℝ} (hδε : Fintype.card b.I * δ ≤ ε)
    (h : ∀ i, (b.lab i).Extract (W i) δ (b.place (R := R)) (b.Copies R)) :
    Nonempty (Amplifier b.layout b.tensor b.Similar b.cost (b.bundle W) ε R) := by
  refine ⟨{
    U := b.Tiles R
    H := b.Copies R
    card := by simp [Tiles]
    place := b.place
    scale := b.scale
    route := ?_ }⟩
  unfold Label.Extract at h
  have hp := CanRoute.pi h
  have hc :
      (∑ i, ((W i).cost - (b.lab i).cost + δ) * Fintype.card (b.Copies R)) ≤
      ((b.bundle W).cost - b.cost + ε) * Fintype.card (b.Copies R) := by
    rw [bundle_cost, cost, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    gcongr
  let e := Equiv.piComm fun (_ : b.Tiles R) i => (b.lab i).Index
  apply (hp.mono hc).reindex e (fun z i h j => z h ⟨i, j⟩)
  · exact fun _ _ _ hx i u _ he => hx u _ he i
  · exact fun _ _ _ hz i h j => hz h ⟨i, j⟩
  · intro x
    simp only [tensor_ne_zero]
    exact forall_comm
  · intro x y hx i u
    exact (b.tensor_ne_zero (x u - y u)).mp (hx u) i
  · intro z
    simp only [bundle_good]
    exact forall_comm

theorem amplifies_of_hasGrid (h : ∀ t : Label, t.HasGrid) :
    Amplifies b.layout b.tensor b.Similar b.cost := by
  classical
  intro ε hε
  let δ := ε / (Fintype.card b.I + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδε : Fintype.card b.I * δ ≤ ε := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hε]
  choose W hW using fun i => b.packed_label i (h _) hδ
  refine ⟨b.bundle W, ?_⟩
  filter_upwards [eventually_all.mpr hW, eventually_gt_atTop 0] with R hh hR
  have : NeZero R := ⟨hR.ne'⟩
  exact b.combine W R hδε hh

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Grid
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grid routing: combinatorics

We give an explicit triangular-grid protocol, as our variant
of the lattice packing and unique routing idea for shared labels
(OpenAI, *Robust Euclidean Tensor Costs and Coefficient Lower Bounds
for Arithmetic Circuits*, in particular section “Correlation with
products of shared labels” and subsection “Shared labels with a
divisible error”). Instead of the parity box and boundary flux,
we can extract straight wires directly by pairing with reflected
triangles.
Here it's convenient to use a full parallelogram, with extra
halo triangles on two sides.

In the ideal configuration there is one variable per face (up
triangle or down triangle). The paths are straight lines along
edges. The signal on a path is constrained to be the difference
“up minus down” at each step. This lets the signal travel the
whole path by purely local rules applied separately at vertices,
given access to triangle sharings.

All path signals can be chosen independently, and determine the
face variables uniquely with a pinning. We give a discrete integration
formula. The variables lie in any abelian group.

In the protocol itself the up triangles are *inputs*, so the
three legs can in fact be independent. Thus we keep a separate
variable for the path signal at each vertex. The constraints are
additive, so uniqueness on ideal configurations also gives uniqueness
when the *difference* of two inputs is ideal.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Triangles and sides -/

variable {R : ℕ}

theorem edge (c : Cell R) (s : Side) (b : Bool) :
    up c (s.pos b) = down (opp c s) (s.neg b) := by
  cases s <;> cases b <;> rfl

/-! ## Paths -/

namespace Line

theorem bounds (p : Line R) {n : ℕ} (hn : n ≤ p.len) :
    (p.coord n).1 ≤ R ∧ (p.coord n).2 ≤ R := by
  rcases p with ⟨k, _|_|_|_⟩ <;> simp only [len, coord] at * <;> omega

theorem step (p : Line R) (i : Fin p.len) (b : Bool) :
    shift (p.coord (endpoint i b)) = up (p.cell i) (p.side.pos b) := by
  rcases p with ⟨k, _|_|_|_⟩ <;> cases b <;> rfl

theorem cover (c : Cell R) (s : Side) :
    ∃ (p : Line R) (i : Fin p.len), p.cell i = c ∧ p.side = s := by
  rcases c with ⟨a, b⟩
  cases s with
  | h => exact ⟨(b, .h), a, rfl, rfl⟩
  | v => exact ⟨(a, .v), b, rfl, rfl⟩
  | d =>
    by_cases h : a.val ≤ b.val
    · let k : Fin R := ⟨b.val - a.val, by omega⟩
      refine ⟨(k, .upper), ⟨a.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega
    · let k : Fin R := ⟨R + b.val - a.val, by omega⟩
      refine ⟨(k, .lower), ⟨b.val, ?_⟩, ?_, rfl⟩
      · simp only [len, k]
        omega
      · simp [cell, k, Fin.ext_iff]
        omega

theorem key_injective : Function.Injective (fun p : Line R => (p.side, p.idx)) := by
  rintro ⟨k, _|_|_|_⟩ ⟨j, _|_|_|_⟩ <;>
    simp [side, idx, Tag.side] <;> omega

end Line

theorem Line.intercept_cell (p : Line R) (i : Fin p.len) :
    intercept (p.cell i) p.side = p.idx := by
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp [cell, side, Tag.side, intercept, idx] <;> omega

/-! ## Face potentials -/

variable {A : Type}

/-- Assign arbitrary signals to the paths. We can integrate them:
make each the up-minus-down difference across every step. -/
theorem integrate [NeZero R] [AddCommGroup A] (w : Line R → A) :
    ∃ (u : Cell R → A) (v : Down R → A), u origin = 0 ∧
      ∀ (p : Line R) (i : Fin p.len),
        u (p.cell i) - v (opp (p.cell i) p.side) = w p := by
  let f := Function.extend (fun p : Line R => (p.side, p.idx)) w (fun _ => 0)
  let F (s : Side) (n : ℕ) := ∑ i ∈ Finset.range n, f (s, i)
  have shiftF (s n) : F s (n + 1) = F s n + f (s, n) :=
    Finset.sum_range_succ _ _
  -- The horizontal, vertical, and diagonal families contribute
  -- separately, each with a cumulative sum.
  let u (c : Cell R) :=
    F .h (c.2.val + 1) - F .v c.1.val - F .d (intercept c .d)
  let v (d : Down R) :=
    F .h d.val.2.val - F .v d.val.1.val -
      F .d (R + d.val.2.val - d.val.1.val)
  have huv (c : Cell R) (s : Side) :
      u c - v (opp c s) = f (s, intercept c s) := by
    cases s <;> simp only [u, v, opp, neighbor, intercept, Fin.val_castSucc, Fin.val_succ]
    · rw [shiftF]
      abel
    · rw [shiftF .v, ← add_assoc R, Nat.add_sub_add_right]
      abel
    · rw [show R + (c.2.val + 1) - c.1.val = R + c.2.val - c.1.val + 1 by omega, shiftF .d]
      abel
  refine ⟨fun c => u c - u origin, fun d => v d - u origin, sub_self _, ?_⟩
  intro p i
  rw [sub_sub_sub_cancel_right, huv, Line.intercept_cell]
  exact Line.key_injective.extend_apply ..

/-- Zero differences mean both potentials are constant. -/
theorem rigid [NeZero R] (u : Cell R → A) (v : Down R → A)
    (he : ∀ (p : Line R) (i : Fin p.len),
      u (p.cell i) = v (opp (p.cell i) p.side)) :
    (∀ c, u c = u origin) ∧ (∀ d, v d = u origin) := by
  have h (c s) : u c = v (opp c s) := by
    obtain ⟨p, i, rfl, rfl⟩ := Line.cover c s
    exact he p i
  suffices hu : ∀ c, u c = u origin by
    refine ⟨hu, ?_⟩
    rintro ⟨d, c, s, rfl⟩
    exact (h c s).symm.trans (hu c)
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    rintro ⟨i, j⟩
    induction i using Fin.induction with
    | succ i ih =>
      rw [← ih, h _ .d, h (_, _) .v]
      rfl
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        rw [← ih, h _ .h, h (_, _) .d]
        rfl

/-! ## Protocol variables -/

theorem read_diag (l : Leg) (x : A) : l.read (diag x) = x := by cases l <;> rfl

theorem Leg.read_sub [Sub A] (l : Leg) (x y : Tri A) :
    l.read (x - y) = l.read x - l.read y := by cases l <;> rfl

theorem Diagonal.diag_fst {t : Tri A} (h : Diagonal t) : diag t.1 = t :=
  Prod.ext rfl (Prod.ext h.1 h.2)

theorem Diagonal.read {t : Tri A} (h : Diagonal t) (l : Leg) :
    l.read t = t.1 :=
  (congrArg l.read h.diag_fst).symm.trans (read_diag l _)

theorem Diagonal.sub [Sub A] {t t' : Tri A} (h : Diagonal t) (h' : Diagonal t') :
    Diagonal (t - t') :=
  ⟨congrArg₂ _ h.1 h'.1, congrArg₂ _ h.2 h'.2⟩

variable [AddCommGroup A] [NeZero R]

namespace Valid

variable {x x' : Input R A} {z z' : Output R A} {a a' : Aux R A}

theorem sub (h : Valid x z a) (h' : Valid x' z' a') :
    Valid (x - x') (z - z') (a - a') := by
  refine ⟨⟨?_, ?_⟩, fun d => (h.2.1 d).sub (h'.2.1 d), fun p =>
    ⟨congrArg₂ _ (h.2.2 p).1 (h'.2.2 p).1, congrArg₂ _ (h.2.2 p).2 (h'.2.2 p).2⟩⟩
  · exact sub_eq_zero.mpr (h.1.1.trans h'.1.1.symm)
  · intro p i b
    have m := h.1.2 p i b
    have m' := h'.1.2 p i b
    unfold Match at *
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Leg.read_sub, m, m']
    abel

theorem step (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (i : Fin p.len) (b : Bool) :
    a.2 p (Line.endpoint i b) =
      (x (p.cell i)).1 - (a.1 (opp (p.cell i) p.side)).1 := by
  have m := h.1.2 p i b
  rw [Match, (hx _).read, (h.2.1 _).read] at m
  exact m

theorem signal (h : Valid x z a) (hx : Ideal x)
    (p : Line R) (j : Fin (p.len + 1)) :
    a.2 p j = (z p.1 p.2).1 :=
  Fin.induction (h.2.2 p).1.symm
    (fun i ih => (h.step hx p i true).trans ((h.step hx p i false).symm.trans ih))
    j

theorem sound (h : Valid x z a) (hx : Ideal x) : Paired z :=
  fun k t => ((h.2.2 (k, t)).2.trans (h.signal hx _ _)).symm

theorem ker (h : Valid x 0 a) (hx : Ideal x) : x = 0 ∧ a = 0 := by
  obtain ⟨hu, hv⟩ := rigid (fun c => (x c).1) (fun d => (a.1 d).1) fun p i =>
    sub_eq_zero.mp ((h.step hx p i false).symm.trans (h.signal hx p _))
  refine ⟨?_, Prod.ext ?_ (funext fun p => funext fun j => h.signal hx p j)⟩
  · funext c
    rw [← (hx c).diag_fst, hu, h.1.1]
    rfl
  · funext d
    rw [← (h.2.1 d).diag_fst, hv, h.1.1]
    rfl

theorem complete (hz : Paired z) : ∃ x a, Ideal x ∧ Valid x z a := by
  let w (p : Line R) := (z p.1 p.2).1
  obtain ⟨u, v, hpin, huv⟩ := integrate w
  refine ⟨fun c => diag (u c), (fun d => diag (v d), fun p _ => w p),
    (fun _ => ⟨rfl, rfl⟩), ⟨hpin, ?_⟩, (fun _ => ⟨rfl, rfl⟩),
    fun p => ⟨rfl, (hz p.1 p.2).symm⟩⟩
  intro p i b
  simp only [Match, read_diag, huv]

end Valid
end OAI.NumberTheory.Transcendence.Tensor.Robust.Grid
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_TargetPrice
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! Targets trivially have the nominal price, by the price rules. -/

section
namespace OAI.NumberTheory.Transcendence.Tensor

theorem IsTarget.tp {X : Type} {L : Layout Plane X} {Y : X → ℂ} {w : ℝ}
    (h : IsTarget L Y w) : TP L Y w := by
  induction h with
  | wire => exact tp_wire _ _ _
  | triple => exact tp_triple _ _ _ _
  | prod h₁ h₂ i₁ i₂ =>
    have := h₁.finite
    have := h₂.finite
    exact i₁.tmul i₂
  | pi h ih =>
    have := fun i => (h i).finite
    exact TP.tpi ih
  | reindex h e he hU ih =>
    have := h.finite
    exact (ih.pull (f := e) (fun _ _ _ => (he ..).mp)).congr fun _ => (hU _).symm

end OAI.NumberTheory.Transcendence.Tensor
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

theorem perim :
    perim3 t.x t.y t.z = (‖t.u‖ + ‖t.v‖ + ‖t.u + t.v‖) / 2 := by
  rw [show t.u + t.v = t.z - t.x by unfold u v; abel,
    perim3, dist_comm t.x, dist_comm t.y t.z]
  simp only [dist_eq_norm, u, v]

theorem cost_nn : 0 ≤ t.cost := by
  rw [cost, perim]
  have := bits_nonneg t.A
  positivity

variable (o : Plane)

theorem site_up (c : Cell R) (l : Leg) :
    t.site R o (up c l) = t.place o c (t.corner l) := by
  cases l <;> simp only [site, up, place, offset, corner, u, v] <;>
    push_cast <;> module

theorem perim_down (d : Down R) :
    perim3 (t.downSite o d .a) (t.downSite o d .b) (t.downSite o d .c) =
      (R : ℝ)⁻¹ * perim3 t.x t.y t.z := by
  let p := t.downSite o d
  have e₁ : p .b - p .a = (R : ℝ)⁻¹ • t.v := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₂ : p .c - p .b = (R : ℝ)⁻¹ • t.u := by
    simp only [p, downSite, down, site, offset]
    push_cast
    module
  have e₃ : p .c - p .a = (R : ℝ)⁻¹ • (t.u + t.v) := by
    rw [smul_add, ← e₁, ← e₂]
    abel
  change perim3 (p .a) (p .b) (p .c) = _
  rw [perim, perim3, dist_comm (p .a), dist_comm (p .b) (p .c)]
  have hn : 0 ≤ (R : ℝ)⁻¹ := by positivity
  simp only [dist_eq_norm, e₁, e₂, e₃, norm_smul, Real.norm_of_nonneg hn]
  ring

theorem site_shift (R : ℕ) (p : Point) :
    t.site R o (shift p) = t.offset R p.1 p.2 + o + (R : ℝ)⁻¹ • t.x := by
  simp only [site, shift, offset]
  push_cast
  module

theorem displacement (p : Line R) (i : ℕ) :
    t.track o p i - t.track o p 0 =
      ((R : ℝ)⁻¹ * i) • t.dir p.side := by
  simp only [track, site_shift, add_sub_add_right_eq_sub]
  rcases p with ⟨k, _|_|_|_⟩ <;>
    simp only [Line.coord, offset, Line.side, Tag.side, dir] <;>
    push_cast <;> module

theorem track_le {C : ℝ} (ho : ‖o‖ ≤ C) (hR : 0 < R) (p : Line R)
    {i : ℕ} (hi : i ≤ p.len) :
    ‖t.track o p i‖ ≤ t.bound C := by
  obtain ⟨h₁, h₂⟩ := p.bounds hi
  rw [track, site_shift, bound]
  apply (norm_add_le ..).trans
  refine add_le_add ((norm_add_le ..).trans
    (add_le_add (t.norm_offset_le hR h₁ h₂) ho)) ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (by exact_mod_cast hR))

/-! ## Pricing the protocol -/

theorem diag_support (x : Tri t.A) : t.tensor x ≠ 0 ↔ Diagonal x := by
  simp [tensor, triple, Diagonal]

theorem in_good (x : Input R t.A) :
    (∀ c, t.tensor (x c) ≠ 0) ↔ Ideal x :=
  forall_congr' fun _ => t.diag_support _

variable (f : Side → Plane)

theorem out_good (z : Output R t.A) :
    (∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) ↔ Paired z := by
  constructor
  · intro h k i
    have hi := tpi_ne_zero.mp (h k) i
    change wire t.A ℂ (z k i) ≠ 0 at hi
    simpa [wire] using hi
  · intro h k
    apply tpi_ne_zero.mpr
    intro i
    change wire t.A ℂ (z k i) ≠ 0
    simpa [wire] using h k i

theorem at_signal (p : Line R) (j : Fin (p.len + 1)) :
    (t.protocol R o f).At (t.track o p j) (fun x => x.2.2 p j) :=
  fun _ _ h => h.2.2 p j rfl

theorem at_up (c : Cell R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (up c l))
      (fun x => l.read (x.1.1 c)) := by
  rw [site_up]
  intro _ _ h
  have he := h.1.1 c _ rfl
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem at_down (d : Down R) (l : Leg) :
    (t.protocol R o f).At (t.site R o (down d l))
      (fun x => l.read (x.2.1 d)) := by
  intro _ _ h
  have he := h.2.1 d
  cases l
  · exact he.1 rfl
  · exact he.2.1 rfl
  · exact he.2.2 rfl

theorem pays_match (p : Line R) (i : Fin p.len) (b : Bool) :
    Pays (t.protocol R o f) (fun x => Match x.1.1 x.2 p i b) 0 := by
  apply Pays.site (t.track o p (Line.endpoint i b))
  intro x y h
  have hs := t.at_signal o f p _ x y h
  rw [track, p.step] at h
  have hu := t.at_up o f _ _ x y h
  rw [edge] at h
  have hd := t.at_down o f _ _ x y h
  simp only [Match, hs, hu, hd]

theorem pays_down (d : Down R) :
    Pays (t.protocol R o f) (fun x => Diagonal (x.2.1 d)) ((R : ℝ)⁻¹ * t.cost) := by
  have h : Pays (t.downLayout o d) Diagonal ((R : ℝ)⁻¹ * t.cost) := by
    rw [cost, ← mul_assoc, ← t.perim_down o d]
    unfold Pays downLayout
    apply (tp_triple _ _ _ t.A).congr
    intro x
    unfold triple ind
    by_cases hx : Diagonal x
    · exact (ite_eq_left hx).trans (ite_eq_left hx).symm
    · exact (ite_eq_right hx).trans (ite_eq_right hx).symm
  exact h.pull fun _ _ _ he => he.2.1 d

theorem pays_connect (p : Line R) :
    Pays (t.protocol R o f) (fun x =>
      (x.1.2 p.1 p.2).1 = x.2.2 p 0 ∧
      (x.1.2 p.1 p.2).2 = x.2.2 p (Fin.last _)) (t.connector o f p * bits t.A) := by
  rw [connector, add_mul]
  apply Pays.both
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).1 rfl) (t.at_signal o f p 0)
  · exact Pays.eq (fun _ _ h => (h.1.2 p.1 p.2).2 rfl) (t.at_signal o f p (Fin.last _))

theorem pays_all_down :
    Pays (t.protocol R o f) (fun x => ∀ d, Diagonal (x.2.1 d)) (t.auxCost R) := by
  classical
  refine (Pays.all (t.pays_down o f)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, auxCost]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) t.cost_nn)
  have hd : Fintype.card (Down R) ≤ Fintype.card (Cell (R + 1)) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at hd
  rw [sq]
  exact_mod_cast hd

theorem pays_protocol [NeZero R] :
    Pays (t.protocol R o f) (fun x => Valid x.1.1 x.1.2 x.2) (t.totalCost R o f) := by
  rw [totalCost, ← zero_add (t.auxCost R + _)]
  apply Pays.both
  · apply Pays.both_zero
    · apply Pays.site
      exact (t.at_up o f (R := R) origin .a).then_apply (· = 0)
    · exact Pays.all_zero fun p => Pays.all_zero fun i =>
        Pays.all_zero fun b => t.pays_match o f p i b
  · exact (t.pays_all_down o f).both (Pays.all (t.pays_connect o f))

theorem extract [NeZero R] {δ : ℝ}
    (hc : t.totalCost R o f ≤ ((t.wires f).cost - t.cost + δ) * R) :
    t.Extract (t.wires f) δ (t.place (R := R) o) (Fin R) := by
  unfold Extract
  rw [Fintype.card_fin]
  refine CanRoute.mono ?_ hc
  change CanRoute (t.inLayout R o) (fun x => ∀ c, t.tensor (x c) ≠ 0)
    (fun x y => ∀ c, t.tensor ((x - y) c) ≠ 0)
    (t.outLayout R f) (fun z => ∀ k, (t.wires f).tensor ℂ (z k) ≠ 0) _
  simp only [in_good, out_good]
  refine CanRoute.additive (N := t.auxLayout R o)
    (fun x => Valid x.1.1 x.1.2 x.2) (t.pays_protocol o f)
    (fun _ _ => Valid.sub)
    (fun _ _ _ hx h => h.sound hx)
    (fun _ => Valid.complete)
    (fun _ _ hx h => h.ker hx)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ => id)

/-! ## The wire length estimate -/

/-- With endpoints far away in direction ±d, the connectors
save the length traversed along d up to an arbitrarily small
error, uniformly on bounded patches. -/
theorem extend_far (d : Plane) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Plane, ∀ (x y : Plane) (s : ℝ),
      ‖x‖ ≤ B → ‖y‖ ≤ B → y - x = s • d →
      dist (-p) x + dist p y ≤ dist (-p) p - s * ‖d‖ + ε := by
  obtain ⟨M, hM, hB⟩ : ∃ M : ℝ, 0 < M ∧ B^2 ≤ M * ε :=
    ⟨_, show 0 < B^2 / ε + 1 by positivity, (div_le_iff₀ hε).mp (by linarith)⟩
  obtain ⟨p, hp, hpd⟩ : ∃ p : Plane, ‖p‖ = M ∧ inner ℝ p d = M * ‖d‖ := by
    by_cases hd : d = 0
    · simpa [hd] using exists_norm_eq Plane hM.le
    refine ⟨(M / ‖d‖) • d, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd)]
  refine ⟨p, ?_⟩
  intro x y s hx hy he
  have len : dist (-p) p = 2 * M := by
    rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hp]
    norm_num
  have proj : inner ℝ p y - inner ℝ p x = s * (M * ‖d‖) := by
    rw [← inner_sub_right, he, real_inner_smul_right, hpd]
  rw [len, dist_comm (-p) x, dist_eq_norm, dist_eq_norm, sub_neg_eq_add, add_comm x p]
  apply le_of_mul_le_mul_left _ hM
  have add := norm_add_sq_real p x
  have sub := norm_sub_sq_real p y
  rw [hp] at add sub
  linarith only [add, sub, proj, hB,
    pow_le_pow_left₀ (norm_nonneg _) hx 2,
    pow_le_pow_left₀ (norm_nonneg _) hy 2,
    sq_nonneg (M - ‖p + x‖), sq_nonneg (M - ‖p - y‖)]

private theorem sum_tag (g : Tag → ℝ) :
    ∑ i, g i = g .h + g .v + g .upper + g .lower := by
  rw [show (Finset.univ : Finset Tag) = {.h, .v, .upper, .lower} by
    ext i; cases i <;> simp]
  simp [add_assoc]

theorem sum_run (k : Fin R) :
    ∑ i, t.run (k, i) = 2 * perim3 t.x t.y t.z := by
  have hR : 0 < (R : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt k.isLt
  rw [sum_tag, perim]
  simp only [run, Line.len, Line.side, Tag.side, dir]
  rw [Nat.cast_sub k.isLt.le]
  field_simp
  ring

theorem connector_budget {ε : ℝ}
    (h : ∀ p : Line R, t.connector o f p ≤ length f p.2 - t.run p + ε) :
    ∑ p : Line R, t.connector o f p * bits t.A ≤
      ((t.wires f).cost - 2 * t.cost + 4 * ε * bits t.A) * R := by
  have he : ∑ _ : Tag, ε = 4 * ε := by rw [sum_tag]; ring
  have hw : (∑ i, length f i) * bits t.A = (t.wires f).cost := by
    rw [Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, mul_comm _ (R : ℝ)]
  conv_rhs =>
    rw [← Fintype.card_fin R, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun k _ => ?_
  apply (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (h (k, i)) (bits_nonneg _)).trans
  dsimp only
  rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_run, he, ← hw, cost]
  exact le_of_eq (by ring)

/-! ## Finishing -/

open Filter

theorem aux_budget {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, t.auxCost R ≤ (t.cost + δ) * R := by
  obtain ⟨k, hk⟩ := exists_nat_gt (3 * t.cost / δ)
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop 1] with R hR h1
  have h : 3 * t.cost ≤ R * δ := (div_le_iff₀ hδ).mp
    (hk.le.trans (by exact_mod_cast hR))
  have h1' : 1 ≤ (R : ℝ) := by exact_mod_cast h1
  have hpos : 0 < (R : ℝ) := zero_lt_one.trans_le h1'
  rw [auxCost]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h hpos.le,
    mul_le_mul_of_nonneg_right h1' t.cost_nn]

theorem hasGrid : t.HasGrid := by
  intro δ hδ C _
  let ε := (δ / 2) / (4 * bits t.A + 1)
  have hn := bits_nonneg t.A
  have hε : 0 < ε := by unfold ε; positivity
  have he : 4 * ε * bits t.A ≤ δ / 2 := by
    have e : ε * (4 * bits t.A + 1) = δ / 2 := div_mul_cancel₀ _ (by positivity)
    linarith only [e, hε]
  choose f hf using fun s => extend_far (t.dir s) (t.bound C) hε
  refine ⟨t.wires f, ?_⟩
  filter_upwards [t.aux_budget (half_pos hδ), eventually_gt_atTop 0] with R haux hR
  intro o ho
  have : NeZero R := ⟨hR.ne'⟩
  apply extract
  have hconn (p : Line R) : t.connector o f p ≤ length f p.2 - t.run p + ε :=
    hf p.side _ _ _
      (t.track_le o ho hR p (Nat.zero_le _))
      (t.track_le o ho hR p le_rfl)
      (t.displacement o p p.len)
  apply (add_le_add haux (t.connector_budget o f hconn)).trans
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [he]) (by positivity)

end Robust.Label

open Robust

/-- Amplification with separation in each support coset. -/
theorem Robust.Book.amplifies (b : Book) :
    Amplifies b.layout b.tensor b.Similar b.cost :=
  b.amplifies_of_hasGrid Label.hasGrid

theorem hasAmplifiers : HasAmplifiers :=
  Book.sufficient Book.amplifies

/-- The robust label obstruction follows from the block wire obstruction. -/
theorem RobustPrice.assemblyStep [BlockObstruction] : RobustPrice := by
  exact Robust.robustPrice hasAmplifiers IsTarget.tp

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Block
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The block obstruction

We suppose that in modular mode, prices realizing the plane are available.
Then fixed-alphabet block discounts at every precision and entropy would
give a modular transaction comparing a product of wires to a strictly
cheaper basket of wires. This contradiction establishes `BlockObstruction`.

For each requested rate, we pass through the discount's alphabet
as an intermediate supply. It is obtained by a *strict* transaction
from the cheaper basket, using our pricing of the synthetic predicate
and tropical comparison. Thus the complex tensors in the alphabet
don't have to be resources in modular mode.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter
variable {S : Type}

open Classical

section Budget

variable {p : S → Plane} (hp : Function.Injective p) {P : ℝ} (hP : 0 < P)
variable [Fintype S]

lemma budget_price {v} (hv : IsPrice Tx v)
    (hd : ∀ a b, distOf v a b = dist (p a) (p b)) :
    v (budget hp hP).traj ≤ P := by
  refine (budget hp hP).price_le hv hP.le ?_
  rintro ⟨⟨a, b⟩, _⟩
  change distOf v a b ≤ dist (p a) (p b) / P * P
  rw [div_mul_cancel₀ _ hP.ne', hd]

variable [Nonempty S] [PriceGeometry]

lemma dist_le_budget {w : Traj S .strict → ℝ} (hw : IsPrice Tx w) (a b : S) :
    distOf w a b ≤
      w (budget hp hP).asStrict.traj / P * dist (p a) (p b) := by
  by_cases e : a = b
  · subst b
    rw [hw.wireLaws.self, dist_self, mul_zero]
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact (budget hp hP).asStrict.price_letter_le hw ⟨⟨a, b⟩, e⟩

variable [MetricResults]

lemma budget_tx {I : Type} [Fintype I] (b : Basket S .strict I)
    (h : ∀ i, ∃ (r : Raw S) (c : ℝ), r.obj = b.letter i ∧
      TP (r.lay.map p) r.val c ∧ c / P ≤ b.weight i) :
    Tx b.traj (budget hp hP).asStrict.traj := by
  apply b.stable.compare (Basket.stable _)
  intro w hw
  refine b.price_le hw (hw.nonneg tx_compatible _) (fun i => ?_)
  obtain ⟨r, c, he, ht, hc⟩ := h i
  rw [← he, ← valOf_raw (w := w)]
  refine (hw.val_tp hp (div_nonneg (hw.nonneg tx_compatible _) hP.le)
    (dist_le_budget hp hP hw) r.ne_zero ht).trans ?_
  rw [div_mul_eq_mul_div, mul_comm, ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right hc (hw.nonneg tx_compatible _)

end Budget

/-! ### Block simulations -/

lemma Avail.zero {X : Type} {L : Layout S X} {A : Set (Obj S)} {k : ℕ}
    (h : A.Nonempty) : Avail A L k 0 := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r, hx, _, Layout.pure_const _ 0, fun _ => by rw [norm_zero]; exact B_nn _, by simp⟩

lemma Raw.exists_one {r : Raw S} (h : r.obj.Allowed .mod) : ∃ x, r.val x = 1 :=
  let ⟨x, hx⟩ := r.exists_ne
  ⟨x, (Obj.allowed_obj.mp h rfl x).resolve_left hx⟩

lemma Sim.trim_powers {A : Set (Obj S)} {p h k n N : ℕ} {r t : Raw S}
    (hs : Sim .mod A p h k t.lay t.val)
    (hr : r.obj.Allowed .mod) (he : t.obj = r.obj ^ N) (hle : n ≤ N) :
    Sim .mod A p h k (r.power n).lay (r.power n).val := by
  let u := r.power (N-n)
  let s := r.power n
  obtain ⟨x, hx⟩ := Raw.exists_one (r := u)
    (by rw [Raw.power_obj]; exact hr.pow _)
  have he' : t.obj = (s.prod u).obj := by
    unfold s u
    rw [he, Raw.prod_obj, Raw.power_obj, Raw.power_obj, ← pow_add, Nat.add_sub_of_le hle]
  have hf : s.lay.Local (s.prod u).lay (fun y => (y, x)) :=
    s.lay.local_id.prod (s.lay.local_const u.lay x)
  exact ((hs.iso he').pull hf).congr (fun y => show s.val y * u.val x = _ by rw [hx, mul_one])

namespace Discount

variable {W : Wires Plane} (M : Model S W)

lemma allowed : (target M).obj.Allowed .mod :=
  (Raw.wires_allowed W).map _

variable {δ η : ℝ} {q : ℕ} (D : BlockDiscount W δ q η)

variable [Fintype S] [Nonempty S] [PriceGeometry] [MetricResults]

omit [PriceGeometry] [MetricResults] in
lemma norm_one_sub (n : ℕ) (hn : 0 < n) (d : ℤ) :
    ((2:ℝ) ^ n)⁻¹ < ‖1 - (2:ℂ) ^ n * d‖ := by
  have h : 2 ≤ (2:ℝ) ^ n := le_self_pow₀ (by norm_num) (by omega)
  refine (inv_lt_one_of_one_lt₀ (one_lt_two.trans_le h)).trans_le ?_
  rw [← Complex.ofReal_intCast, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  rcases le_or_gt d 0 with hd | hd
  · refine le_trans ?_ (le_abs_self _)
    rw [le_sub_comm, sub_self]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Int.cast_nonpos.mpr hd)
  · refine le_trans ?_ (neg_le_abs _)
    have := h.trans (le_mul_of_one_le_right (by positivity)
      (show (1:ℝ) ≤ d by exact_mod_cast (show 1 ≤ d by omega)))
    linarith only [this]

include M D in
lemma delta_le (hq : 0 < q) : δ ≤ W.cost := by
  obtain ⟨J, hJ, h⟩ := D.expansion 1
  obtain ⟨x, hx⟩ := Raw.exists_one (Raw.wires_allowed W)
  obtain ⟨d, hd⟩ := h (fun _ _ => x)
  change W.tensor ℂ x = 1 at hx
  simp only [hx, Finset.prod_const_one, Fintype.prod_unique, mul_one] at hd
  have hne : ∑ f ∈ J, D.z (f default) (fun _ => x) ≠ 0 := by
    intro he
    rw [he, sub_zero] at hd
    exact (norm_one_sub _ (Nat.mul_pos hq Fintype.card_pos) d).not_ge hd

  obtain ⟨f, hf, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have g := hJ f hf
  rw [Fintype.sum_unique, Nat.cast_one, mul_one] at g
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left
    ((price_nonneg M D _ (fun he => hz (congrFun he _))).trans g)
    (Nat.cast_pos.mpr Fintype.card_pos))

variable (hδ : 0 < δ) (hP : 0 < W.cost - δ/2)

lemma alphabet_tx :
    Tx (alphabet M D hδ hP).traj (budget M.inj hP).asStrict.traj := by
  apply budget_tx
  intro i
  exact ⟨_, _, rfl, letter_tp M D i,
    div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hP.le⟩

lemma word_avail (n k : ℕ)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (f : Fin k → D.I)
    (hf : ∑ i, D.price (f i) ≤ (W.cost-δ) * k * Fintype.card D.H) :
    Avail ((alphabet M D hδ hP).traj.atN n) ((block M D).lay.pow k) 0
      (tpi fun i => D.z (f i)) := by
  by_cases hz : ∀ i, D.z (f i) ≠ 0
  swap
  · push Not at hz
    obtain ⟨i, hi⟩ := hz
    have e : (tpi fun i => D.z (f i)) = 0 :=
      funext fun _ => Finset.prod_eq_zero (Finset.mem_univ i) (congrFun hi _)
    rw [e]
    exact .zero (Traj.nonempty _ _)

  let g (i) : {j // D.z j ≠ 0} := ⟨f i, hz i⟩
  refine ⟨Raw.pi (fun i => letter M D (g i)), ?_, Realizes.refl _ _⟩
  rw [Raw.pi_obj]
  refine (alphabet M D hδ hP).menu_mono ?_
    ((alphabet M D hδ hP).word_mem Finset.univ g)
  simp only [alphabet, g, ← Finset.sum_div, div_le_iff₀ hP, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith only [hf, hsize]

lemma play (n k e : ℕ) (hn : n ≤ k * Fintype.card D.H)
    (hsize : (W.cost-δ*3 / 4) * k * Fintype.card D.H ≤ n * (W.cost-δ/2))
    (hc : Nat.card (Fin k → D.I) ≤ 2 ^ e) :
    Play .mod (q * n) e 0 ((ray .mod (target M).obj).atN n)
      ((alphabet M D hδ hP).traj.atN n) := by
  have he : ((block M D).power k).obj = (target M).obj ^ (k * Fintype.card D.H) := by
    rw [Raw.power_obj, block, Raw.pi_obj, Finset.prod_const, Finset.card_univ, ← pow_mul,
      mul_comm]
  rw [ray_atN (allowed M), ← Raw.power_obj]
  refine Play.singleton (Sim.trim_powers ?_ (allowed M) he hn)
  obtain ⟨J, hJ, h⟩ := D.expansion k
  refine ⟨J, inferInstance, (fun f => tpi fun i => D.z (f.val i)),
    (Nat.card_le_card_of_injective _ Subtype.val_injective).trans hc,
    (fun f => word_avail M D hδ hP n k hsize f (hJ f f.property)), ?_⟩

  intro x
  obtain ⟨z, hz⟩ := h x
  rw [J.sum_subtype (p := (· ∈ J)) (fun _ => Iff.rfl), mul_assoc] at hz
  exact Close.mono ⟨(z:GaussianInt), by rw [map_intCast]; exact hz⟩
    (Nat.mul_le_mul_left q hn)

lemma run (d : ℕ) (hd : 0 < d) (he : η = (4 * d : ℝ)⁻¹) :
    Run .mod q d (ray .mod (target M).obj).atN (alphabet M D hδ hP).traj.atN := by
  let N := Fintype.card D.H
  have hN : 0 < N := Fintype.card_pos
  refine ⟨0, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (2 * d),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((N * (W.cost-δ/2)) / (δ/4)))] with n hn hnd hndelta
  let k := n / N + 1
  have hle : n ≤ k * N := by
    rw [show k * N=n / N * N + N by dsimp [k]; rw [add_mul, one_mul]]
    exact (Nat.lt_div_mul_add hN).le
  have hge : k * N ≤ n + N := by
    dsimp [k]
    rw [add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  rw [zero_mul]
  apply play M D hδ hP n k _ hle

  · have l : (n : ℝ) ≤ (k:ℝ) * N := by exact_mod_cast hle
    have g : (k:ℝ) * N ≤ n + (N:ℝ) := by exact_mod_cast hge
    rw [div_le_iff₀ (by positivity)] at hndelta
    linarith only [hndelta, mul_le_mul_of_nonneg_right l hδ.le,
      mul_le_mul_of_nonneg_right g hP.le]
  · subst η
    apply card_small_of_rate d n hd hnd
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) D.card_le _).trans ?_
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    calc
      _ = (4 * (d:ℝ))⁻¹ * (k * N) := by rw [mul_assoc, mul_comm (k:ℝ)]
      _ ≤ (4 * (d:ℝ))⁻¹ * (2 * (n:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast show k * N ≤ 2 * n by omega
      _ = _ := by field_simp <;> ring

include hδ in
lemma tx (h : ∀ q η, 0 < η → Nonempty (BlockDiscount W δ q η)) :
    Tx (ray .mod (target M).obj) (budget M.inj hP).traj := by
  intro q d hd
  have hpos : 0 < d * 2 := by omega
  obtain ⟨E⟩ := h (q + 1) _ (by positivity : 0 < (4 * ((d * 2 : ℕ):ℝ))⁻¹)
  exact (run M E hδ hP _ hpos rfl).compose (alphabet M E hδ hP).traj.bound
    (fun q => (alphabet_tx M E hδ hP q _ hpos).of_strict)

end Discount

open Discount

theorem obstruction [PriceGeometry] [MetricResults]
    (plane : ∀ (S : Type) [Fintype S] [Nonempty S] (p : S → Plane),
      (wireFamily .mod).good (fun a b => dist (p a) (p b))) : BlockObstruction where
  forbid W δ hδ h := by
    obtain ⟨S, _, _, p, f, hp, hr⟩ := finite_sites _ (endpoints_finite W)
    let M : Model S W := ⟨p, hp, f, hr⟩
    obtain ⟨D⟩ := h 1 1 one_pos
    have hP : 0 < W.cost-δ/2 := by linarith only [delta_le M D Nat.one_pos, hδ]
    obtain ⟨v, hv, he⟩ := plane S M.p
    have hd a b : distOf v a b = dist (M.p a) (M.p b) := congrFun (congrFun he a) b
    have eq : v (ray .mod (target M).obj) = W.cost := by
      rw [target, hv.wires_map, Wires.cost]
      exact Finset.sum_congr rfl (fun i _ => by
        rw [hd, M.eq _ (src_mem W i), M.eq _ (dst_mem W i)])

    have g := (hv.mono (tx M hδ hP h)).trans (budget_price M.inj hP hv hd)
    rw [eq] at g
    linarith only [g, hδ]

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ845VU.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.instCompactSpacePoints _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.instFintypeKeysOfFinite _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instNonemptyAmbient
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.diag_swap _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

lemma pair_pow {a b c d w} : (pair a b c d 1).obj ^ w = (pair a b c d w).obj := by
  have e : (Fin w → Label 1) ≃ Label w :=
    Fintype.equivOfCardEq (by simp [Label])
  simp only [pair, Raw.prod_obj, mul_pow, Raw.edge_pow, Raw.edge_equiv _ _ e]

lemma pair_price {v} (hv : IsPrice Tx v) (a b c d : S) :
    v (ray .mod (pair a b c d 1).obj) = distOf v a b + distOf v c d := by
  rw [pair, Raw.prod_obj, ray_mul (Raw.edge_allowed _ _) (Raw.edge_allowed _ _), hv.mul]
  rfl

lemma boundary_of_mem {w x} (h : x ∈ sides.traj.atN w) :
    ∃ u v, u + v ≤ w ∧ x = (boundary u v).obj := by
  obtain ⟨p, hp, rfl⟩ := h
  refine ⟨p false, p true, ?_, ?_⟩
  · simp [Basket.cost, sides] at hp
    rw [add_comm]
    exact_mod_cast hp
  · rw [Basket.pack, Fintype.prod_bool, mul_comm]
    exact congrArg₂ (· * ·) pair_pow pair_pow

lemma tx [PriceGeometry]
    (h : ∀ v : Traj S .mod → ℝ, IsPrice Tx v → ¬ NonTree (distOf v)) :
    Tx (ray .mod (cross 1).obj) sides.traj := by
  refine (stable_ray pair_allowed).compare sides.stable (fun v hv => ?_)
  have hx : distOf v 0 2 + distOf v 1 3 ≤
      max (distOf v 0 1 + distOf v 2 3) (distOf v 0 3 + distOf v 2 1) :=
    le_of_not_gt fun g => h v hv ⟨_, _, _, _, g⟩
  rw [pair_price hv]
  rw [hv.wireLaws.comm 2 1, add_comm (distOf v 0 3),
    ← pair_price hv 0 1, ← pair_price hv 1 2] at hx
  have g (i) := sides.price_letter_le hv i
  have he (i) : sides.weight i = 1 := rfl
  simp only [he, one_mul] at g
  exact hx.trans (max_le (g false) (g true))

/-! ### Real tables from a complex dyadic contraction -/

local notation "gi" => GaussianInt.toComplex

lemma entry_mul (z w : GaussianInt) (i j : Bool) :
    entry (z * w) i j = ∑ b, entry z i b * entry w b j := by
  rw [Fintype.sum_bool]
  cases i <;> cases j <;> simp only [entry, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

lemma re_prod (a b c d : GaussianInt) :
    (a * b * c * d).re = ∑ p, entryProd a b c d p := by
  change entry (a * b * c * d) false false = _
  simp only [mul_assoc, entry_mul, Fintype.sum_prod_type, Finset.mul_sum, entryProd]

lemma entry_le {z : GaussianInt} {k : ℕ} (h : ‖gi z‖ ≤ B k) (i j : Bool) :
    |entry z i j| ≤ 2 ^ k := by
  have hr := (Complex.abs_re_le_norm _).trans h
  have hi := (Complex.abs_im_le_norm _).trans h
  rw [GaussianInt.re_toComplex, B] at hr
  rw [GaussianInt.im_toComplex, B] at hi
  cases i <;> cases j <;> simp only [entry, abs_neg] <;>
    [exact_mod_cast hr; exact_mod_cast hi; exact_mod_cast hi; exact_mod_cast hr]

lemma scaled_re {a b c d : GaussianInt} {a' b' c' d' : ℂ} {k : ℕ}
    (ha : 2 ^ k * a' = gi a) (hb : 2 ^ k * b' = gi b)
    (hc : 2 ^ k * c' = gi c) (hd : 2 ^ k * d' = gi d) :
    (a'*b'*c'*d').re = ∑ p, (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * (entryProd a b c d p : ℝ) := by
  have eq : ((2 ^ (k * 4):ℝ):ℂ) * (a'*b'*c'*d') = gi (a * b * c * d) := by
    rw [pow_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_ofNat,
      map_mul, map_mul, map_mul, ← ha, ← hb, ← hc, ← hd]
    ring
  have h := congrArg Complex.re eq
  rw [Complex.re_ofReal_mul, GaussianInt.re_toComplex, re_prod, Int.cast_sum] at h
  rw [← Finset.mul_sum, ← h, zpow_neg, zpow_natCast, inv_mul_cancel_left₀ (by positivity)]

variable {u v w : ℕ}

lemma diag_sum (g : (boundary u v).X → ℂ) :
    ∑ y, (boundary u v).val y * g y =
      ∑ i, ∑ j, ∑ a, ∑ b, g (diag i j a b) := by
  change ∑ y, (wire _ ℂ y.1.1 * wire _ ℂ y.1.2 *
    (wire _ ℂ y.2.1 * wire _ ℂ y.2.2)) * g y = _
  simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
  simp [wire, diag]

lemma real_tables (g : S → ((boundary u v).X × (cross w).X) → ℂ)
    (hg : ∀ s, ((boundary u v).lay.prod (cross w).lay).At s (g s))
    (hwidth : u + v ≤ w) {k C : ℕ} (hk : k * 4 ≤ C * w)
    (hd : ∀ s x, Dyadic k (g s x)) (hb : ∀ s x, ‖g s x‖ ≤ B k) :
    ∃ t : Path → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w, (∀ p, (t p).Small C) ∧
      ∀ x, (∑ y, (boundary u v).val y * ∏ s, g s (y, x)).re = ∑ p, amount (t p) x := by
  choose z hz using hd
  let T (s : S) (r r' : Bool) : Table w u v := fun x i a =>
    entry (z s (diag i i a a, same x)) r r'
  have ht s r r' x i a : |T s r r' x i a| ≤ 2 ^ (C * w) := by
    refine entry_le ?_ _ _
    rw [← hz, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (hb _ _) (B_nn k)).trans ?_
    exact le_trans (B_add k k).symm.le (B_mono (by omega))
  refine ⟨(fun p => ⟨u, v, hwidth, T 0 false p.1, T 1 p.1 p.2.1, T 2 p.2.1 p.2.2,
    T 3 p.2.2 false, -((k * 4 : ℕ):ℤ)⟩), fun p => ⟨?_, ht _ _ _, ht _ _ _, ht _ _ _, ht _ _ _⟩, ?_⟩
  · change |-((k * 4 : ℕ):ℤ)| ≤ _
    rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast hk
  intro x
  rw [diag_sum]
  simp only [Complex.re_sum, Fin.prod_univ_four, amount, Term.contract,
    Int.cast_sum, Finset.mul_sum]
  symm
  change ∑ p : Path, ∑ i, ∑ j, ∑ a, ∑ b,
    (2:ℝ) ^ (-((k * 4 : ℕ):ℤ)) * ((entryProd (z 0 (diag i i b b, same x.1.1))
      (z 1 (diag i i a a, same x.2.1)) (z 2 (diag j j a a, same x.1.2))
      (z 3 (diag j j b b, same x.2.2)) p : ℤ):ℝ) = _
  iterate 4
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun _ _ => ?_)
  refine (scaled_re ?_ ?_ ?_ ?_).symm
  all_goals
    rw [← hz]
    refine congrArg _ (hg _ _ _ ?_)
    simp +decide [diag, same, cross, boundary, horiz, vert, pair, Raw.edge, Raw.prod, Raw.of,
      Layout.wire]

lemma tables_of_piece {k C : ℕ} {G : (cross w).X → ℂ}
    (hk : 1 ≤ k) (hc : (roundCost S * k) * 4 ≤ C * w)
    (hb : ∀ x ∈ sides.traj.atN w, x.Bounded k)
    (hg : Avail (sides.traj.atN w) (cross w).lay k G) :
    ∃ (F : (cross w).X → ℂ) (t : Path → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w), (∀ p, (t p).Small C) ∧
      (∀ x, Close .mod k (G x) (F x)) ∧
      (∀ x, (F x).re = ∑ p, amount (t p) x) := by
  obtain ⟨r, hr, hg⟩ := hg
  obtain ⟨u, v, hwidth, eq⟩ := boundary_of_mem hr
  have hbk : (boundary u v).Bounded k :=
    Obj.bounded_obj.mp (hb _ (eq ▸ hr))
  obtain ⟨g, ha, hd, hb', he⟩ := (hg.source eq).round_factors hk hbk
  obtain ⟨t, ht, ht'⟩ := real_tables g ha hwidth hc hd hb'
  exact ⟨_, t, ht, he, ht'⟩

lemma close_real {x y : ℂ} {p : ℕ} (h : Close .mod p x y) :
    ∃ z : ℤ, |x.re-y.re - 2 ^ p * z| ≤ (B p)⁻¹ := by
  obtain ⟨a, ha⟩ := h
  have g := (Complex.abs_re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.sub_re, ← Complex.ofReal_ofNat, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, GaussianInt.re_toComplex] at g
  exact ⟨_, g⟩

lemma crossingRule (htx : Tx (ray .mod (cross 1).obj) sides.traj) : CrossingRule := by
  intro A D hD
  obtain ⟨L, hL⟩ := htx (A + 1) (D * 2) (by omega)
  obtain ⟨M, hM⟩ := sides.traj.bound
  let K := L + M + (A + 2)
  let C := 4 * (roundCost S * K)
  refine ⟨C, ?_⟩
  filter_upwards [hL, hM, eventually_ge_atTop (6 * D)] with w hL hM hw
  have hk : A * w + 1 + w / (D * 2) ≤ K * w := by
    unfold K
    rw [add_mul, add_mul A]
    have := Nat.div_le_self w (D * 2)
    omega
  have hc : (roundCost S * (K * w)) * 4 ≤ C * w := by
    unfold C
    rw [mul_comm, mul_assoc, mul_assoc]
  have hb : ∀ x ∈ sides.traj.atN w, x.Bounded (K * w) := fun x hx =>
    (hM x hx).mono (Nat.mul_le_mul_right _ (by unfold K; omega))
  have g := hL (cross w) (by unfold cross; rw [ray_atN pair_allowed, pair_pow]; exact Set.mem_singleton _)
  obtain ⟨I, _, G, hI, hG, he⟩ := g.mono (q := A * w + 1) (by rw [add_mul]; omega)
    le_rfl (Nat.mul_le_mul_right w (show L ≤ K by unfold K; omega))
  have hk1 : 1 ≤ K * w := Nat.mul_pos (by unfold K; omega) (by omega)
  choose F t hs hGF hF using fun i => tables_of_piece hk1 hc hb (hG i)
  let e := (Fintype.equivFin (I × Path)).symm
  refine ⟨_, (fun j => t (e j).1 (e j).2), ?_, (fun _ => hs _ _), ?_⟩
  · rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, show Fintype.card Path = 2 ^ 3 by simp [Path]]
    refine (Nat.mul_le_mul_right _ hI).trans ?_
    rw [← pow_add, ← Nat.div_div_eq_div_mul]
    have := (Nat.le_div_iff_mul_le hD).mpr hw
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro x₁ x₂ x₃ x₄
    let x : (cross w).X := ((x₁, x₃), (x₂, x₄))
    have heq : ((cross w).val x).re = if x₁=x₃ ∧ x₂=x₄ then 1 else 0 := by
      change (wire _ ℂ x.1 * wire _ ℂ x.2).re = _
      by_cases h₁ : x₁=x₃ <;> by_cases h₂ : x₂=x₄ <;> simp [wire, x, h₁, h₂]
    have h := close_real ((he x).trans (.sum hI (fun i => (hGF i x).mono hk)))
    have he' : ∑ j, amount (t (e j).1 (e j).2) x = (∑ i, F i x).re := by
      rw [e.sum_comp (fun y => amount (t y.1 y.2) x), Fintype.sum_prod_type,
        Complex.re_sum]
      simp_rw [hF]
    rw [heq, ← he'] at h
    exact h

lemma nonTree [PriceGeometry] [NoCrossing] :
    ∃ d : Distance S, (wireFamily .mod).good d ∧ NonTree d := by
  by_contra! h
  exact NoCrossing.impossible (crossingRule (tx (fun v hv => h _ ⟨v, hv, rfl⟩)))

end Square

open WireGeometry Diagonal

theorem assemblyStepBlock [PriceGeometry] [MetricResults] [NoCrossing] :
    BlockObstruction := by
  obtain ⟨d, hd, hnt⟩ := Square.nonTree
  exact obstruction fun _ _ _ p => MetricResults.plane _ hd hnt p

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end

section
-- module Solutions.OAIQ845VU.ExtendedRiemannHypothesis_Price_TensorHeight
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A tensor profile with a height obstruction

Combine the diagonal estimates with the geometric price bounds and
transference. Cube amplification then provides the height obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

open OAI.NumberTheory.Transcendence Tensor Diagonal WireGeometry
open OAI.NumberTheory.Transcendence.Schanuel

private theorem noCrossing : NoCrossing := by
  have panels := @HasPanelCert.assemblyStep HasNames.assemblyStep
  have compression := @PatchImpliesCompression.assemblyStep_s845 panels
    HasOpenLift.assemblyStep_s845 SparseGenus.assemblyStep_s845 HasSeparator.assemblyStep
  have meso := @HasMeso.assemblyStep Graded.Numeric.assemblyStep
  have phaseA := @CompressionImpliesPhaseA.assemblyStep_s845 SparseGenus.assemblyStep_s845 meso
  exact NoCrossing.assemblyStep Host.assemblyStep_s845 CrossingImpliesPatch.assemblyStep_s845
    compression phaseA Recut.assemblyStep_s845

/-- A tight conic profile with a height obstruction on each number field containing `i`. -/
theorem heightObstruction : TensorHeight.HeightObstruction := by
  have block := @Tropical.assemblyStepBlock PriceGeometry.assemblyStep_s845
    MetricResults.assemblyStep_s845 noCrossing
  have laws := @TensorPrice.of_estimates_s845 Arith.TransferLaws.assemblyStep_s845
    (@RobustPrice.assemblyStep block) PriceGeometry.assemblyStep_s845
  exact TensorHeight.HeightObstruction.of_estimates laws (@Cube.of_estimates_s845 laws)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ845VU.ABC_HeightPrice_Close
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.CDGA.instModuleDeg0CarrierECx _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Diff.instAlgebraDeg0Cdga _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instAlgebraDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.Exterior.instIsScalarTowerDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.GA.instAlgebraDeg0Carrier _root_.OAI.NumberTheory.Transcendence.GA.instModuleDeg0Piece _root_.OAI.NumberTheory.Transcendence.GA.instSMulDeg0Piece _root_.OAI.NumberTheory.Transcendence.PLRingSh.instCommMonoidStalk _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAmbient _root_.OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.instFintypeAperture
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ABC.Cost.Scene.A_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.L_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.M_mem _root_.OAI.NumberTheory.ABC.Cost.Scene.T_mem _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Price input over every number field

Use the ERH construction producing both PF comparison and
archimedean obstruction over subfields of ℂ containing i.
Descend, then apply our menu result.
-/

namespace OAI.NumberTheory.ABC.HeightPrice

open NumberField
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Price Price.Height

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

private theorem arch_restrict (i : K →+* F) {H : ColdPrice F} (ha : ArchOnly H) :
    ArchOnly (H.restrict i) := by
  intro X _ L T hT hi hall
  apply ha L (T := i ∘ T) (by simpa [funext_iff] using hT)
    (fun x => (hi x).map_of_comp_eq (.id ℤ) i (Subsingleton.elim ..))
  intro n
  obtain ⟨E, Z, he, hE, hZ⟩ := hall n
  refine ⟨i ∘ E, i ∘ Z, funext fun x => ?_, fun w => hE (w.comap i), hZ⟩
  have he' := congrArg i (congrFun he x)
  simpa [tpow_apply] using he'

private theorem pf_restrict (i : K →+* F) {H : ColdPrice F} (hp : H.ProductFormulaAt (.id F)) :
    (H.restrict i).ProductFormulaAt (.id K) := by
  intro X _ L T hT hi s t ht
  obtain ⟨P, hP, h⟩ := hp.from_subfield i L hT hi s ht
  let Q (v : s) : (H.restrict i).Sample (.id K) t v := {
    av := (P v).2.av.comp i.injective
    price := (P v).2.price.restrict i (fun _ => rfl)
    av_map := hP v
    upper := by
      intro X _ M T hi'
      exact (P v).2.upper (T := i ∘ T) M hi' }
  exact ⟨Q, h⟩

open IntermediateField in
theorem exists_price_s845_oai : HasPrice := by
  intro K _ _
  -- Embed, then adjoin i.
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let F := f.fieldRange
  let G := ℚ⟮Complex.I⟯
  let B := F ⊔ G
  have : FiniteDimensional ℚ F := f.equivFieldRange.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ G := adjoin.finiteDimensional (IsIntegral.of_pow two_pos (by rw [Complex.I_sq]; exact (isIntegral_one (R := ℚ)).neg) : IsIntegral ℚ Complex.I)
  have : FiniteDimensional ℚ B := by unfold B; infer_instance
  let C := B.toSubfield
  have : NumberField C := show NumberField B from .mk
  have hI : Complex.I ∈ C :=
    (show G ≤ B from le_sup_right) (mem_adjoin_simple_self ℚ Complex.I)
  let i : K →+* C :=
    ((inclusion (show F ≤ B from le_sup_left)).comp f.equivFieldRange.toAlgHom).toRingHom
  -- Both properties for one price.
  obtain ⟨H, ha, htp⟩ := exists_of_heightObstruction heightObstruction C hI
  have hp : H.ProductFormulaAt (.id C) := Envelope.thermalize H (archOnly_height_s845 ha) htp
  exact ⟨H.restrict i, menu_s845 (arch_restrict i ha), pf_restrict i hp⟩

end OAI.NumberTheory.ABC.HeightPrice
end

theorem solution : type_of% @OAI.NumberTheory.ABC.HeightPrice.exists_price_s845_oai := @OAI.NumberTheory.ABC.HeightPrice.exists_price_s845_oai
