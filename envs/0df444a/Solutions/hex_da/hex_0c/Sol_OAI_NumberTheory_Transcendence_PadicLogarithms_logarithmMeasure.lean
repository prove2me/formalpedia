-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:44:56.708747+00:00
-- url     : https://prove2.me/submissions/d1482a39-bc57-4493-bf56-a95ab764c0ea

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Ring.Ultra
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.Nullstellensatz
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
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Definitions.hex_d8.hex_57.Def_PadicLogarithms
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_a5.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_FiniteTransfer_assembled
import Theorems.hex_a4.hex_42.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_costSpecs
import Theorems.hex_43.hex_7b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeLeft
import Theorems.hex_e1.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_envelopeRight
import Theorems.hex_60.hex_8b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLe
import Theorems.hex_42.hex_fc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_d3.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideHead
import Theorems.hex_b1.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_wideTail
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
import Theorems.hex_87.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_scale
import Theorems.hex_64.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_single
import Theorems.hex_7c.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeL
import Theorems.hex_d3.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_takeR
import Theorems.hex_46.hex_87.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM
import Theorems.hex_92.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP
import Theorems.hex_4b.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM
import Theorems.hex_de.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP
import Theorems.hex_d5.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE
import Theorems.hex_c7.hex_a6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT
import Theorems.hex_7b.hex_0a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish
import Theorems.hex_a6.hex_ca.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full
import Theorems.hex_33.hex_46.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul
import Theorems.hex_be.hex_7f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM
import Theorems.hex_8e.hex_43.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq
import Theorems.hex_4d.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev
import Theorems.hex_74.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE
import Theorems.hex_f8.hex_41.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT
import Theorems.hex_d8.hex_70.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM
import Theorems.hex_a3.hex_d2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP
import Theorems.hex_b5.hex_dd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum
import Theorems.hex_43.hex_a9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail
import Theorems.hex_59.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM
import Theorems.hex_cc.hex_39.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP
import Theorems.hex_65.hex_3a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Project_posLt
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_0c.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_reflex
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_98.hex_1e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_44.hex_16.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_a2.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_c8.hex_89.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_42.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_b6.hex_21.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_add
import Theorems.hex_36.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_mul
import Theorems.hex_c9.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_b2.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_02.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowTwo
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_8e.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_pow_rules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_ec.hex_55.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard
import Theorems.hex_1b.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_splitGuard
import Theorems.hex_1d.hex_ee.Thm_OAI_NumberTheory_Transcendence_LoopD_WorldLaw_assembled
import Theorems.hex_89.hex_c5.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11416
import Theorems.hex_cf.hex_83.Thm_OAI_NumberTheory_Transcendence_LoopD_ec53842_526_1_11423
import Theorems.hex_f8.hex_9b.Thm_OAI_NumberTheory_Transcendence_Mobile_MobilePrinciple_assembled
import Theorems.hex_19.hex_c0.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_LocalLaw_assemblyStep
import Theorems.hex_5b.hex_6a.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_Torus_Spec_assembled
import Theorems.hex_99.hex_da.Thm_OAI_NumberTheory_Transcendence_PadicLogarithms_algebraicIndependent_logarithms
import Theorems.hex_b7.hex_cb.Thm_OAI_NumberTheory_Transcendence_Shared_GenericPoint_Internal_here

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Diophantine_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine transfer: interfaces for assembly

* `FiniteTransfer`: fixed degrees; includes the `p`-adic case.
* `HybridTransfer`: growing degrees and quasi-polynomial measures in ℂ.

All tuple indices here in Type.
-/

section

namespace OAI.NumberTheory.Transcendence.Arith
open MvPolynomial

/-! ## Fixed degree -/

export FiniteTransfer (hasFiniteMeasure_iff_int)

section

variable {K : Type} [NormedField K] [CharZero K]

namespace HasFiniteMeasure

export FiniteTransfer (individual boxes finiteBranches of_algebraic)

lemma fdt_adjoin [FiniteTransfer] {ι : Type} [Finite ι] {x : ι → K}
    (hx : HasFiniteMeasure x) :
    FiniteDiophantineType (IntermediateField.adjoin ℚ (Set.range x) : Set K) := by
  intro κ _ y hy
  exact hx.of_algebraic fun j ↦ isAlgebraic_algebraMap (⟨y j, hy j⟩ : IntermediateField.adjoin ℚ _)

end HasFiniteMeasure

namespace FiniteDiophantineType

export FiniteTransfer (adjoin algebraicClosure)

end FiniteDiophantineType

end

/-! ## Linear-hybrid to growing, finite, quasi -/

/-! ## Growing estimates -/

end OAI.NumberTheory.Transcendence.Arith
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Galois
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.Emb.Stage.instNumberFieldSubtypeMemIntermediateFieldRatField _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instIsProbabilityMeasureGQHaarGQ _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Absolute Galois groups

`GQ` is the Galois group of the algebraic numbers inside `ℂ`, with its Krull topology.
`GK K` is the subgroup fixing the algebraic numbers in a field `K` inside `ℂ`.

This file provides a few reusable lemmas about the topology and a convenience API for the
interaction between `IntermediateField ℚ ℂ` and `IntermediateField ℚ qbar`.

For the `.instances` diamond between the `Algebra ℚ _` instances on intermediate fields,
`attribute [local implicit_reducible] RingHom.codRestrict Rat.castHom` may help.
-/

section
noncomputable section

open IntermediateField Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.Transcendence

/-! ### The Krull topology -/

/-! ### Global groups -/

variable (K : IntermediateField ℚ ℂ)

theorem isClosed_GK : IsClosed (GK K : Set GQ) :=
  InfiniteGalois.fixingSubgroup_isClosed (qPart K)

instance compactSpace_GK : CompactSpace (GK K) :=
  isCompact_iff_compactSpace.mp (isClosed_GK K).isCompact

/-! ### Number fields inside `ℂ` -/

section Finite

variable [NumberField K]

theorem isOpen_GK : IsOpen (GK K : Set GQ) := fixingSubgroup_isOpen _

theorem index_GK : (GK K).index = Module.finrank ℚ K :=
  ((equivQPart K).toLinearEquiv.finrank_eq.trans
    (IntermediateField.finrank_eq_fixingSubgroup_index qbar (qPart K))).symm

instance finiteIndex_GK : (GK K).FiniteIndex where
  index_ne_zero := by rw [index_GK]; exact Module.finrank_pos.ne'

end Finite

/-- Every open subgroup is some `GK`. -/
theorem exists_GK_eq (U : Subgroup GQ) (h : IsOpen (U : Set GQ)) :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ GK L = U := by
  let L := fixedField U
  have he : L.fixingSubgroup = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen h⟩
  have hf : FiniteDimensional ℚ L :=
    (InfiniteGalois.isOpen_iff_finite L).mp (by rw [he]; exact h)
  have : NumberField L := NumberField.of_module_finite ℚ _
  exact ⟨L.map qbar.val, inferInstance, (GK_map L).trans he⟩

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Often
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Positive proportions of Galois conjugates

`Often δ P` says that a property holds for all members of some clopen set of the
absolute Galois group of Haar mass at least `δ`. This formulation (as opposed to
requiring only an outer measure bound) facilitates product formula arguments with
arbitrary extensions of averaging on cylinders.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith

open MeasureTheory


open scoped Often

namespace Often

variable {δ δ' : ℝ} {P P' : GQ → Prop}

lemma mono (h : Often δ P) (hδ : δ' ≤ δ) (hp : ∀ g, P g → P' g) : Often δ' P' :=
  let ⟨s, hs, hle, h⟩ := h
  ⟨s, hs, hδ.trans hle, fun g hg => hp g (h g hg)⟩

lemma mass_subgroup (H : Subgroup GQ) (hH : IsOpen (H : Set GQ)) :
    haarGQ.real H = (H.index : ℝ)⁻¹ := by
  have : H.FiniteIndex := by
    obtain ⟨K, _, rfl⟩ := exists_GK_eq H hH
    first | (set_option synthInstance.maxHeartbeats 20000 in infer_instance) | exact Measure.isProbabilityMeasure_map (by first | fun_prop | assumption | (apply Measurable.aemeasurable; solve_by_elim) | (apply Continuous.aemeasurable; solve_by_elim) | (apply MeasureTheory.MeasurePreserving.aemeasurable; solve_by_elim) | (apply MeasureTheory.Measure.QuasiMeasurePreserving.aemeasurable; solve_by_elim) | exact (continuous_eval_const _).aemeasurable | (apply Measurable.aemeasurable; measurability) | measurability)
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real_def] using congrArg ENNReal.toReal
    (MeasureTheory.Subgroup.index_mul_measure H hH.measurableSet haarGQ)

end Often

end OAI.NumberTheory.Transcendence.Arith
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Generate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Generating the log-linear diagram for `scl`

Given real comparisons, introduce LP variables for real expressions occurring
in them and for auxiliary expressions including logarithms. Add guarded
linear constraints (rules) by applying theorems about supported operations.

* `Gen.M`: builder monad. Intern real expressions as variables. Some light
  head normalization by *definitional* equality. Otherwise syntactic,
  except that definitional equality is also tried on apparent matches up to
  implicit/proof arguments.
* `lemmaAt`: apply rule theorem(s) based on the syntax. We assume standard
  instances, numerals etc. Proof checking up to Lean as usual.
* `visit`: emit rules based on the syntax, which can introduce more terms.
  E.g., a product will generally introduce logs — important for cancellation
  across inequalities with common factors. `close`: breadth-first expansion.
* Numerical coefficients: recognize some syntax trees as syntactically
  evaluating to rational numbers and shortcut this expansion (for speed
  and simplicity). In particular, multiplying by the coefficient gives
  a linear equation, recorded without conditions or auxiliary quantities.
  Preserve the log aspect too, with approximation of logs of constants.
* `deepen`: heuristically add more logs, increasing coverage where log
  cuts could help.
* `Monomial`: short AC product keys with proofs.
* `Expand`:
  * lift "rewrites" such as x = y + z (a rule on linear terms, possibly
    guarded) to products: from a product involving x add the corresponding
    products involving y and z, and a rule by distributivity. Don't go
    for full expansion; do some of it when it seems affordable.
  * create explicit "gap" terms (`gapsFor`), especially for asymptotics
    with exponents known strictly ordered. E.g., with a < b, this can
    help show that b log x beats a log x by a lot.
-/


/-!
# Distributivity

The diagram already supports scale-separated inequalities through
logs even without using distributivity explicitly. Here we target
tighter ones and exact cancellation, by lifting linear relations
to products. A particularly important case: the law of exponents
`L(x^(a+b)) = (a+b)*Lx = a*Lx + b*Lx`.
-/

namespace OAI.NumberTheory.Transcendence.Arith.Scl.Monomial

section

namespace Proof

theorem rfl' (x : ℝ) : x = x := rfl

end Proof

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Monomial
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_Kalman_Reach
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The positive law of control
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman
open Arith Matrix

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {gal : GK K →* GL ι (ZMod (level s p))} {e : ι → ℤ}

lemma project_mul_mem {v : ι → ℤ}
    (h : (fun i => (v i : ZMod (primary s p))) ∈ reachable s p K gal e) (t : ℕ) :
    (fun i => project s p (t * (v i : ZMod (level s p)))) ∈ reachable s p K gal e := by
  simp only [map_mul, map_natCast, map_intCast]
  exact Submodule.smul_mem _ (t : ZMod (primary s p)) h

theorem ControlLaw.assemblyStep (h : ReachLaw) : ControlLaw := by
  filter_upwards [h] with s h
  intro p K hK ι _ _ P gal continuous B obs f e v test reaches
  obtain ⟨d, hd, win⟩ := h p test.prime_le K test.field_le ι test.dim_le gal continuous e
  exact obs f e v test d hd _ (fun t => project_mul_mem reaches t) win

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_Kalman_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Emb.base_galois _root_.OAI.NumberTheory.Transcendence.Mobile.family_label _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.alpha_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.gal_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_level_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.kum_one _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_ne_zero _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.root_pow _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_kum _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.LogData.zero_root _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_alpha _root_.OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.zero_beta _root_.OAI.NumberTheory.Transcendence.mem_logSpace _root_.OAI.NumberTheory.Transcendence.tateChar_ne_zero _root_.OAI.NumberTheory.Transcendence.tateChar_one _root_.OAI.NumberTheory.Transcendence.tateChar_pow _root_.OAI.NumberTheory.Transcendence.tateRoot_ne_zero _root_.OAI.NumberTheory.Transcendence.tateRoot_pow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A digital winning strategy

Think of eliminating one p-adic digit at a time — not in the full lattice
but in the **reachable module** L, which need not be saturated.

On a layer p^j L / p^(j+1) L, the directions p^j g·e span by definition.
Use a bound on the layer cardinality twice:

* We only need a bounded number of such directions.
* We can arrange (with the required Haar mass) to swing any chosen
  direction into the controllable position p^j e.

Thus if the labels are in the span of k directions, one move puts them
in the span of k−1 (the others in the swung frame).

At the end everything is zero modulo the primary part of the modulus;
the terminal width easily covers the rest.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Kalman

open Matrix Arith Function Submodule


/-! ## Two uses of torsion counting -/

variable {ι : Type} [Fintype ι]

lemma card_by_torsion {m n : ℕ} [NeZero n] (hm : 0 < m) {X : Type} (f : X → ι → ZMod n)
    (hf : Injective f) (ht : ∀ x i, m • f x i = 0) :
    Nat.card X ≤ m ^ Fintype.card ι := by
  let g (x : X) (i : ι) : {a : ZMod n // m • a = 0} := ⟨f x i, ht x i⟩
  refine (Nat.card_le_card_of_injective g (fun x y h =>
    hf (funext fun i => congrArg Subtype.val (congrFun h i)))).trans ?_
  rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact Nat.pow_le_pow_left (IsAddCyclic.card_nsmul_eq_zero_le hm) _

/-- Coloring cosets of mL in L. -/
lemma card_color {m n : ℕ} [NeZero n] (hm : 0 < m)
    (L : Submodule (ZMod n) (ι → ZMod n)) :
    ∃ f : L → Fin (m ^ Fintype.card ι), ∀ x y, f x = f y →
      ∃ z : L, m • z.val = x.val - y.val := by
  let a : L →+ L := nsmulAddMonoidHom m
  let Q := L ⧸ a.range
  have hc : Nat.card Q ≤ m ^ Fintype.card ι := by
    change a.range.index ≤ _
    rw [AddSubgroup.index_range]
    apply card_by_torsion hm (fun x => x.val.val)
    · intro x y h; exact Subtype.ext (Subtype.ext h)
    · intro x i
      exact congrFun (congrArg Subtype.val (show a x.val = 0 from x.prop)) i
  let f (q : Q) := Fin.castLE hc (Finite.equivFin Q q)
  have hf : Injective f := (Fin.castLE_injective hc).comp (Finite.equivFin Q).injective
  refine ⟨fun x => f ↑x, fun x y h => ?_⟩
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (hf h)
  exact ⟨z, congrArg Subtype.val hz⟩

variable {s : ℕ} {p : Nat.Primes} {K : IntermediateField ℚ ℂ}

lemma card_null :
    ({x : ι → ZMod (level s p) | proj x = 0} : Set _).ncard ≤ extra s ^ Fintype.card ι := by
  rw [← Nat.card_coe_set_eq]
  apply card_by_torsion (NeZero.pos _) _ Subtype.val_injective
  rintro ⟨x, hx⟩ i
  change extra s • x i = 0
  have h : (x i).cast = (0 : ZMod (primary s p)) := congrFun hx i
  rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
  rw [← ZMod.natCast_zmod_val (x i), nsmul_eq_mul, mul_comm, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]
  exact mul_dvd_mul_right h _

/-! ## A covering lemma -/

open MeasureTheory in
open scoped Arith.Often in
lemma often_cover [NumberField K] {n : ℕ} (r : Fin n → GK K)
    {P : Set (GK K)} (hP : IsClopen P) (hc : ∀ g : GK K, ∃ i, r i * g ∈ P) :
    Often ((n * (Module.finrank ℚ K : ℝ))⁻¹) fun g =>
      ∃ hg : g ∈ GK K, (⟨g, hg⟩ : GK K) ∈ P := by
  let S := Subtype.val '' P
  have hS : IsClopen S :=
    ⟨(isClosed_GK K).isClosedEmbedding_subtypeVal.isClosedMap _ hP.1,
      (isOpen_GK K).isOpenEmbedding_subtypeVal.isOpenMap _ hP.2⟩
  have h : (GK K : Set GQ) ⊆ ⋃ i, ((r i : GQ) * ·) ⁻¹' S := by
    intro g hg
    obtain ⟨i, hi⟩ := hc ⟨g, hg⟩
    exact Set.mem_iUnion.mpr ⟨i, _, hi, rfl⟩
  have hmass := (measureReal_mono (μ := haarGQ) h).trans (measureReal_iUnion_fintype_le _)
  rw [Often.mass_subgroup _ (isOpen_GK K), index_GK] at hmass
  simp only [Measure.real_def, measure_preimage_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hmass
  have hn : (0 : ℝ) < n := by obtain ⟨i, -⟩ := hc 1; exact_mod_cast i.pos
  refine ⟨S, hS, ?_, ?_⟩
  · rwa [mul_inv, inv_mul_le_iff₀ hn]
  · rintro _ ⟨g, hg, rfl⟩; exact ⟨g.prop, hg⟩

/-! ## Layers -/

namespace Plant

variable [DecidableEq ι] (V : Plant s p K ι)
local notation "R" => ZMod (primary s p)
local notation "N" => (p.val ^ Fintype.card ι)

lemma layer_mem (j : ℕ) (g : GK K) : V.dir j g ∈ V.layer j :=
  subset_span (Set.mem_range_self _)

lemma layer_zero : V.layer 0 = reachable s p K V.gal V.e := by
  unfold layer dir
  simp only [pow_zero, one_smul]
  rfl

lemma layer_last : V.layer (digits s) = ⊥ := by
  have h : (p.val : R) ^ digits s = 0 := by
    rw [← Nat.cast_pow]
    exact ZMod.natCast_self _
  simp [layer, dir, h]

variable (j : ℕ)

lemma dir_next (g : GK K) : (p.val : R) • V.dir j g = V.dir (j+1) g := by
  rw [dir, dir, pow_succ', mul_smul]

lemma layer_next : V.layer (j+1) ≤ V.layer j := by
  apply span_le.mpr
  rintro _ ⟨g, rfl⟩
  rw [← dir_next]
  exact smul_mem _ _ (V.layer_mem j g)

lemma layer_times {x : ι → R} (hx : x ∈ V.layer j) :
    p.val • x ∈ V.layer (j+1) := by
  rw [← Nat.cast_smul_eq_nsmul R]
  have H : V.layer j ≤ (V.layer (j+1)).comap ((p.val : R) • LinearMap.id) := by
    apply span_le.mpr
    rintro _ ⟨g, rfl⟩
    change (p.val : R) • V.dir j g ∈ V.layer (j+1)
    rw [dir_next]
    exact V.layer_mem _ _
  exact H hx

lemma dir_one : V.dir j 1 ∈ R ∙ V.impulse := by
  apply mem_span_singleton.mpr
  exact ⟨(p.val : R)^j, by simp [dir, act]⟩

lemma act_dir (g h : GK K) : V.act g (V.dir j h) = V.dir j (g*h) := by
  rw [dir, dir, map_smul]
  simp [act, Matrix.map_mul]

lemma act_layer (g : GK K) : V.layer j ≤ (V.layer j).comap (V.act g) := by
  apply span_le.mpr
  rintro _ ⟨h, rfl⟩
  change V.act g _ ∈ V.layer j
  rw [act_dir]
  exact V.layer_mem _ _

/-- Represent the orbit directions up to the next layer. -/
lemma representatives :
    ∃ r : Fin N → GK K, ∀ g : GK K, ∃ i, V.dir j g - V.dir j (r i) ∈ V.layer (j+1) := by
  obtain ⟨f, hf⟩ := card_color p.2.pos (V.layer j)
  let x (g : GK K) : V.layer j := ⟨_, V.layer_mem j g⟩
  let c := f ∘ x
  refine ⟨invFun c, fun g => ⟨c g, ?_⟩⟩
  obtain ⟨z, hz⟩ := hf (x g) (x (invFun c (c g))) (invFun_eq (f := c) ⟨g, rfl⟩).symm
  exact hz ▸ V.layer_times j z.prop

lemma continuous_dir : Continuous (V.dir j) := by
  unfold dir act
  refine Continuous.comp (f := V.gal)
    (g := fun g => (p.val : R)^j • (((g.val.map (project s p)).mulVecLin) V.impulse))
    continuous_of_discreteTopology V.continuous

/-- A given direction swings into the controllable position modulo the
next layer. -/
lemma swing [NumberField K] (w : GK K) :
    Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      V.act ⟨g, hg⟩ (V.dir j w) - V.dir j 1 ∈ V.layer (j+1) := by
  simp only [act_dir]
  let P := (fun g : GK K => V.dir j (g*w) - V.dir j 1) ⁻¹' (V.layer (j+1) : Set _)
  have hP : IsClopen P :=
    (isClopen_discrete _).preimage
      (((V.continuous_dir j).comp (continuous_id.mul continuous_const)).sub continuous_const)
  -- Cover by the translates indexed by the orbit representatives.
  -- Given g, use the representative for g*w; translating back gets into P.
  obtain ⟨r, hr⟩ := V.representatives j
  refine (often_cover (fun i => (r i)⁻¹) hP ?_).mono V.mass (fun _ => id)
  intro g
  obtain ⟨i, hi⟩ := hr (g*w)
  have h := V.act_layer (j+1) (r i)⁻¹ hi
  rw [mem_comap, map_sub, act_dir, act_dir, inv_mul_cancel, ← mul_assoc] at h
  exact ⟨i, h⟩

/-! ## Packets -/

/-- One step of the game if after swing only an impulse component needs
correcting. Lift its negative coefficient to a natural strictly below
the primary modulus; no control of the label beyond that modulus is needed. -/
lemma extend {d : ℕ} {L : Submodule R (ι → R)}
    (h : Often (Real.exp (-((s:ℝ)^2))) fun g => ∃ hg : g ∈ GK K,
      ∃ L', V.Good d L' ∧ L ≤ (L' ⊔ R ∙ V.impulse).comap (V.act ⟨g, hg⟩)) :
    V.Good (d+1) L := by
  rw [Good, Win]
  apply h.mono le_rfl
  rintro g ⟨hg, L', win, le⟩
  refine ⟨hg, _, win, ?_⟩
  let σ : GK K := ⟨g, hg⟩
  intro x hx
  obtain ⟨y, hy, z, hz, eq⟩ := mem_sup.mp (mem_comap.mp (le hx))
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  let c := (-a).val
  have hc : (c : R) = -a := ZMod.natCast_zmod_val _
  have move :
      proj ((V.gal σ).val *ᵥ x + fun i => c * (V.e i : ZMod (level s p))) =
      V.act σ (proj x) + (-a) • V.impulse := by
    funext i
    rw [proj, Pi.add_apply, map_add, RingHom.map_mulVec, map_mul, map_natCast, map_intCast, hc]
    rfl
  rw [show σ = ⟨g, hg⟩ from rfl, ← eq, neg_smul, add_neg_cancel_right] at move
  subst y
  exact ⟨c, (ZMod.val_lt _).le, hy⟩

lemma base_packet {k : ℕ} (w : Fin k → GK K) : V.layer (j+1) ≤ V.packet j w :=
  le_sup_left

lemma mem_packet {k : ℕ} (w : Fin k → GK K) (i : Fin k) :
    V.dir j (w i) ∈ V.packet j w :=
  mem_sup_right (subset_span ⟨i, rfl⟩)

lemma full_packet : ∃ w : Fin N → GK K, V.layer j = V.packet j w := by
  obtain ⟨w, hw⟩ := V.representatives j
  refine ⟨w, le_antisymm (span_le.mpr ?_) (sup_le (V.layer_next j) (span_le.mpr ?_))⟩
  · rintro _ ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := hw g
    exact (sub_mem_iff_left _ (V.mem_packet j w i)).mp (V.base_packet j w hi)
  · rintro _ ⟨i, rfl⟩
    exact V.layer_mem _ _

/-- Induction on the packet width. In the step, swing the first direction
to the controllable position and keep the packet of swung remaining directions. -/
lemma from_next [NumberField K] {d : ℕ} (h : V.Good d (V.layer (j+1))) :
    V.Good (d + N) (V.layer j) := by
  suffices hpacket : ∀ k (w : Fin k → GK K), V.Good (d+k) (V.packet j w) by
    obtain ⟨w, hw⟩ := V.full_packet j
    rw [hw]
    exact hpacket N w
  intro k
  induction k with
  | zero => simpa [packet]
  | succ k ih =>
    intro w
    apply V.extend
    apply (V.swing j (w 0)).mono le_rfl
    rintro g ⟨hg, hs⟩
    let σ : GK K := ⟨g, hg⟩
    let w' (i : Fin k) := σ * w i.succ
    refine ⟨hg, _, ih w', sup_le ?_ (span_le.mpr ?_)⟩
    · exact (V.act_layer _ σ).trans (comap_mono ((V.base_packet j w').trans le_sup_left))
    rintro _ ⟨i, rfl⟩
    change V.act σ (V.dir j (w i)) ∈ V.packet j w' ⊔ R ∙ V.impulse
    cases i using Fin.cases with
    | zero =>
      exact mem_sup.mpr ⟨_, V.base_packet j w' hs, _, V.dir_one j, sub_add_cancel ..⟩
    | succ i =>
      rw [act_dir]
      exact mem_sup_left (V.mem_packet j w' i)

lemma finish [NumberField K] (h : extra s ^ Fintype.card ι ≤ lastWidth s) :
    V.Good (digits s * N) (reachable s p K V.gal V.e) := by
  suffices haux : ∀ j ≤ digits s, V.Good ((digits s - j) * N) (V.layer j) by
    simpa [layer_zero] using haux 0 (Nat.zero_le _)
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [layer_last, Nat.sub_self, zero_mul, Good, Win]
    simp only [mem_bot]
    exact card_null.trans h
  | of_succ j hj ih =>
    rw [show digits s - j = digits s - (j+1) + 1 by omega, add_one_mul]
    exact V.from_next _ ih

end Plant

/-! ## Estimates -/

lemma extra_bound {b : ℕ} (hs : 2 ≤ s) (hb : b ≤ s) : extra s ^ b ≤ lastWidth s := by
  rw [extra_def, lastWidth_def]
  have h : 5000 + 1 + 1 ≤ (6000 : ℕ) := by decide
  generalize 5000 = n at h ⊢
  generalize 6000 = m at h ⊢
  have h₂ : 2 ^ (s ^ n) + 1 ≤ 2 ^ (s ^ (n+1)) :=
    Nat.pow_lt_pow_right (by decide) (Nat.pow_lt_pow_right hs (Nat.lt_succ_self n))
  calc
    _ ≤ (2 ^ (s ^ (n+1))) ^ s :=
      (Nat.pow_le_pow_right (Nat.succ_pos _) hb).trans (Nat.pow_le_pow_left h₂ _)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by omega) h)

lemma depth_bound {b k : ℕ} {x : ℝ} (hp : p.val ≤ s) (hk : b + k ≤ s)
    (hx : x ≤ Real.exp s ^ k) :
    (↑(p.val ^ b) : ℝ) * x ≤ Real.exp ((s:ℝ)^2) := by
  have hp' : (p.val : ℝ) ≤ Real.exp s :=
    (Nat.cast_le.mpr hp).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [Nat.cast_pow]
  calc
    _ ≤ Real.exp s ^ b * Real.exp s ^ k :=
      mul_le_mul_of_nonneg (pow_le_pow_left₀ (by positivity) hp' _) hx (by positivity)
        (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← Real.exp_nat_mul, sq]
      gcongr

theorem ReachLaw.assemblyStep : ReachLaw := by
  filter_upwards [Filter.eventually_ge_atTop 40000] with s hs
  intro p hp K hK hdeg ι _ _ hb gal hg e
  have hb' : Fintype.card ι + 20000 ≤ s := by nlinarith only [hb, hs, sq_nonneg ((Fintype.card ι : ℤ)-1)]
  have mass : Real.exp (-((s:ℝ)^2)) ≤
      ((↑(p.val ^ Fintype.card ι) : ℝ) * Module.finrank ℚ K)⁻¹ := by
    have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
    have := p.2.pos
    rw [Real.exp_neg]
    apply inv_anti₀ (by positivity)
    refine depth_bound (k := 1) hp (by omega) ((Nat.cast_le.mpr hdeg).trans ?_)
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_one]
    conv_rhs => rw [← mul_one (s:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp 1]) _
  let V : Plant s p K ι := ⟨gal, e, hg, mass⟩
  refine ⟨_, ?_, V.finish (extra_bound (by omega) (by omega))⟩
  rw [Nat.cast_mul, mul_comm]
  apply depth_bound hp hb'
  rw [digits_def, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _

end OAI.NumberTheory.Transcendence.MixedTate.Kalman
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_GenericPoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Working at a generic point

Shared tactic to organize asymptotic arguments in the project. Think
of it as `filter_upwards` with deferred choice of the filter sets,
or a little bit like working in a nonstandard extension (but **everything here
is just a finite intersection of filter sets**).

Use `generic_point i => ...` to prove a goal `∀ᶠ i in L, P i`. It introduces
`i`; continue proving `P i`. Later in the block, to use an eventual fact
`h : ∀ᶠ i in L, Q i` from the outer context:

* `have hi := event_here i h` gives `hi : Q i`.
* Alternatively use tactic `it_suffices_eventually i` on goal `Q i`; continue
  proving `∀ᶠ i in L, Q i` in the **outer** context.

Example (also import Mathlib.Order.Filter.AtTopBot.Basic):

```
open Filter

example : ∀ᶠ i : ℕ in atTop, ∀ᶠ j : ℕ in atTop, 1 ≤ j := by
  generic_point i =>
    generic_point j =>
      have hi := event_here i (eventually_ge_atTop 1)
      apply hi.trans
      it_suffices_eventually j
      exact eventually_ge_atTop i
```

## Usage details

* `generic_point i` focuses. Finish inside its block. Can nest.
* `event_here i (...)`: term in parentheses **elaborated back in the
  outer context**, where you started `generic_point i`. So beware
  shadowed names. Syntax like `event_here i h` for an identifier.
  Doesn't propagate expected type to the argument in general; make
  sure the event term can be elaborated.
* Use with a goal syntactically `∀ᶠ` and no unsolved metavariables;
  similarly for eventual facts. (Use `show` / `change` as necessary.)
* Calls must be in the active `generic_point` scope, with a local context
  extending the one it introduced. E.g., **avoid cases/revert/subst/clearing
  on the pre-block variables** (can break dependency/access). Prefer
  destructuring them before starting. Usually fine to do cases on variables
  introduced later. Don't rely on elaborate combinations with tactics
  that transform the local context.
* **Bind the result before passing to other tactics.** E.g.:
  `have hi := event_here i h; simp only [hi]`, **not** `simp only [event_here i h]`.
  As with anything assigning existing metavariables, don't use inside
  arguments to tactics which may postpone, use temporary metavariable state,
  discard assignments, etc. E.g. the second form with `simp` can cause kernel
  errors (`simp` elaborates lemmas in temporary state and can discard
  assignments needed to typecheck them). Likewise don't use
  `it_suffices_eventually` (or automation using this API) inside such arguments.
* Slot count: by default 64 calls for the given generic point; can set
  with e.g. `generic_point 128 i => ...`.
* If other trouble interacting with tactics, try moving calls earlier.
  Ultimately you can always use `filter_upwards` explicitly.

## Implementation

Improvement on proving many local estimates as lemmas just to thread
them through `filter_upwards` at the beginning. This tactic works by
preallocating a pool of holes (metavariables for events, i.e., sets
bundled with proofs of filter membership) and doing a `filter_upwards` with
their intersection. Inside the block, we have a local proof (marked
implementation detail) of membership of `i` in that event. To
`event_here` one of our events we assign a free slot and project.
The metavariable mechanism checks scope, plus of course kernel
checking of final proofs.

Storage: balanced binary tree of slots; left child of root is a reserved
slot used for querying the outer scope. Internal tactics inspect this tree to
find the scope and to locate free slots. See `getGenericPoints`,
`Generic.inOuterCtx`, `Generic.takeEvent`.
-/

namespace OAI.NumberTheory.Transcendence.Shared.GenericPoint

section

open Filter

universe u

namespace Internal

section

variable {α : Type u} {l : Filter α}

/-- The entry point rule. -/
theorem enter {p : α → Prop} (events : Event l)
    (proof : ∀ i, At events i → p i) : l.Eventually p :=
  events.proof.mono fun i hi => proof i ⟨hi⟩

end

end Internal


end

end OAI.NumberTheory.Transcendence.Shared.GenericPoint
end

section
-- module Solutions.OAIQ840LP.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar bookkeeping for LoopD

Uses the shared `scl` tactic to verify the rather generous scale choices.
-/

namespace OAI.NumberTheory.Transcendence.LoopD

open Mobile PolyAction MixedTate.Kalman Filter

private theorem ec53842_526_1_9 :
    ∀ {f g : Real → Prop}, @Eq (Real → Prop) f g → ∀ (a : Real), @Eq Prop (f a) (g a) :=
  @congrFun' Real Prop

private theorem ec53842_526_1_29 :
    ∀ {f g : Real → Real}, @Eq (Real → Real) f g → ∀ (a : Real), @Eq Real (f a) (g a) :=
  @congrFun' Real Real

private theorem ec53842_526_1_42 :
    ∀ {f g : Nat → Real}, @Eq (Nat → Real) f g → ∀ (a : Nat), @Eq Real (f a) (g a) :=
  @congrFun' Nat Real

private theorem ec53842_526_1_71 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Nat), @Eq Nat a₁ a₂ → @Eq Nat (f a₁) (f a₂) :=
  @congrArg Nat Nat

private theorem ec53842_526_1_80 :
    ∀ {a₁ a₂ : Nat} (f : Nat → Real), @Eq Nat a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Nat Real

private theorem ec53842_526_1_91 :
    ∀ {a₁ a₂ : Real} (f : Real → Real), @Eq Real a₁ a₂ → @Eq Real (f a₁) (f a₂) :=
  @congrArg Real Real

private theorem ec53842_526_1_104 :
    ∀ {f₁ f₂ : Real → Real} {a₁ a₂ : Real}, @Eq (Real → Real) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Real (f₁ a₁) (f₂ a₂) :=
  @congr Real Real

private theorem ec53842_526_1_117 :
    ∀ {f₁ f₂ : Real → Prop} {a₁ a₂ : Real}, @Eq (Real → Prop) f₁ f₂ → @Eq Real a₁ a₂ → @Eq Prop (f₁ a₁) (f₂ a₂) :=
  @congr Real Prop

private theorem ec53842_526_1_170 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Real), @Eq Real a₁ a₂ → @Eq (Real → Real) (f a₁) (f a₂) :=
  @congrArg Real (Real → Real)

private theorem ec53842_526_1_172 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false

private theorem ec53842_526_1_176 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false

private theorem ec53842_526_1_178 :
    ∀ {a₁ a₂ : Real} (f : Real → Real → Prop), @Eq Real a₁ a₂ → @Eq (Real → Prop) (f a₁) (f a₂) :=
  @congrArg Real (Real → Prop)

private theorem ec53842_526_1_184 :
    ∀ {a₁ a₂ : Real} (f : Real → Nat → Real), @Eq Real a₁ a₂ → @Eq (Nat → Real) (f a₁) (f a₂) :=
  @congrArg Real (Nat → Real)

private theorem ec53842_526_1_202 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_176 (nat_lit 0)

private theorem ec53842_526_1_231 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec53842_526_1_172 (nat_lit 0)

private theorem ec53842_526_1_262 :
    ∀ {p : Nat → Prop}, @Filter.Eventually Nat p ec53842_526_1_64 → ∀ (i : Nat), p i → p i :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.here Nat ec53842_526_1_64

private theorem ec53842_526_1_273 :
    ∀ (x : @Subtype Nat ec53842_526_1_4), ec53842_526_1_4 (@Subtype.val Nat ec53842_526_1_4 x) :=
  @Subtype.prop Nat ec53842_526_1_4

private theorem ec53842_526_1_312 :
    ∀ (n : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 n)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) n) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow ec53842_526_1_234

private theorem ec53842_526_1_316 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_202 (nat_lit 1)

private theorem ec53842_526_1_318 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  ec53842_526_1_231 (nat_lit 1)

private theorem ec53842_526_1_320 :
    ∀ (b : Nat), @LE.le Nat instLENat ec53842_526_1_234 b → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast b) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe ec53842_526_1_234

private theorem ec53842_526_1_322 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec53842_526_1_202 (nat_lit 64)

private theorem ec53842_526_1_355 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  ec53842_526_1_202 (nat_lit 0)

private theorem ec53842_526_1_367 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 4194308) ec53842_526_1_222 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_370 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_381 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_412 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s ec53842_526_1_222 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_420 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_186 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_440 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s ec53842_526_1_186 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_454 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_462 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_186) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_186

private theorem ec53842_526_1_475 :
    @Eq Real ec53842_526_1_335 ec53842_526_1_335 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec53842_526_1_335

private theorem ec53842_526_1_477 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec53842_526_1_222) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4194308) ec53842_526_1_222

private theorem ec53842_526_1_533 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → @LE.le Real Real.instLE ec53842_526_1_335 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335

private theorem ec53842_526_1_595 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_602 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_624 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_631 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s ec53842_526_1_464 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_637 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12582916) ec53842_526_1_369 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_656 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_659 :
    ∀ (n : Nat), @Eq Real ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) → And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@Nat.cast Real Real.instNatCast n)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowTwo ec53842_526_1_520

private theorem ec53842_526_1_685 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_713 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec53842_526_1_537 b → @LT.lt Real Real.instLT b c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec53842_526_1_537

private theorem ec53842_526_1_751 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec53842_526_1_369), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 s ec53842_526_1_369 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12582916) ec53842_526_1_369

private theorem ec53842_526_1_753 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec53842_526_1_464 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_754 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_755 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec53842_526_1_464) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec53842_526_1_464

private theorem ec53842_526_1_765 :
    ∀ (n : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast n) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_520

private theorem ec53842_526_1_784 :
    @Eq Real ec53842_526_1_520 ec53842_526_1_520 :=
  @Eq.refl Real ec53842_526_1_520

private theorem ec53842_526_1_792 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s ec53842_526_1_652 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_886 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_915 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_935 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 83888720) ec53842_526_1_652 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_989 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) ec53842_526_1_652) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 83888720) ec53842_526_1_652

private theorem ec53842_526_1_1048 :
    @LE.le Real Real.instLE ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_1362 :
    @LE.le Real Real.instLE ec53842_526_1_1329 ec53842_526_1_1329 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_1329

private theorem ec53842_526_1_1393 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.true ec53842_526_1_1329

private theorem ec53842_526_1_1396 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 n x → @LT.lt Real Real.instLT ec53842_526_1_1329 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.true ec53842_526_1_1329

private theorem ec53842_526_1_1420 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 → @LT.lt Real Real.instLT ec53842_526_1_1329 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329

private theorem ec53842_526_1_1435 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_1329 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_1329) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_1329) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_1329 (nat_lit 1048576)

private theorem ec53842_526_1_1679 :
    ∀ (c : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576

private theorem ec53842_526_1_1706 :
    ∀ (x y a b : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 x) a → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) b → @Eq Real x y → @Eq Real a b :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist ec53842_526_1_1638

private theorem ec53842_526_1_1711 :
    @Eq Real ec53842_526_1_1638 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single ec53842_526_1_1638

private theorem ec53842_526_1_1715 :
    ∀ (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR ec53842_526_1_1638

private theorem ec53842_526_1_1719 :
    ∀ (y a b c : Real), @Eq Real ec53842_526_1_1638 a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge ec53842_526_1_1638

private theorem ec53842_526_1_1781 :
    ∀ (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false ec53842_526_1_1638

private theorem ec53842_526_1_1820 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_563) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_563 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_259)

private theorem ec53842_526_1_2134 :
    ∀ (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 c) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL ec53842_526_1_1638 ec53842_526_1_335

private theorem ec53842_526_1_2294 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_270 ec53842_526_1_1825 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2350 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2353 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_270 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825

private theorem ec53842_526_1_2354 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1576) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1576 ec53842_526_1_335 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec53842_526_1_2396 :
    @LE.le Real Real.instLE ec53842_526_1_2272 ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_2272

private theorem ec53842_526_1_2426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_2306 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2306

private theorem ec53842_526_1_2435 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2436 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_2272 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_2272) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_2272) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_2272 (nat_lit 1048576)

private theorem ec53842_526_1_2441 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272

private theorem ec53842_526_1_2442 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 n x → @LT.lt Real Real.instLT ec53842_526_1_2272 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_2272

private theorem ec53842_526_1_2445 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) ec53842_526_1_335)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec53842_526_1_1696 ec53842_526_1_335 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo

private theorem ec53842_526_1_2795 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_2361

private theorem ec53842_526_1_2808 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_2361

private theorem ec53842_526_1_2815 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 ec53842_526_1_222 ec53842_526_1_2361 :=
  ec53842_526_1_412 ec53842_526_1_2361

private theorem ec53842_526_1_2898 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 → @LT.lt Real Real.instLT ec53842_526_1_2272 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_2272

private theorem ec53842_526_1_2912 :
    @LE.le Real Real.instLE ec53842_526_1_335 ec53842_526_1_563 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_563 ec53842_526_1_335 ec53842_526_1_1820

private theorem ec53842_526_1_3045 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_186 d) :=
  ec53842_526_1_375 ec53842_526_1_2687

private theorem ec53842_526_1_3055 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_186 ec53842_526_1_2687 :=
  ec53842_526_1_440 ec53842_526_1_2687

private theorem ec53842_526_1_3056 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_186 d) :=
  ec53842_526_1_454 ec53842_526_1_2687

private theorem ec53842_526_1_3142 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_218 ec53842_526_1_2745 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3148 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3153 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_306 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3155 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_306 ec53842_526_1_2741 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741

private theorem ec53842_526_1_3156 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745

private theorem ec53842_526_1_3162 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_214 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3165 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_214 ec53842_526_1_2717 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717

private theorem ec53842_526_1_3190 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3141

private theorem ec53842_526_1_3196 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3141

private theorem ec53842_526_1_3209 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3152

private theorem ec53842_526_1_3244 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3141 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_3141 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3141

private theorem ec53842_526_1_3254 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_3152 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3152

private theorem ec53842_526_1_3538 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_222 ec53842_526_1_3269 :=
  ec53842_526_1_412 ec53842_526_1_3269

private theorem ec53842_526_1_3562 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_3269

private theorem ec53842_526_1_3564 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_3269

private theorem ec53842_526_1_3672 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 :=
  ec53842_526_1_533 ec53842_526_1_563 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule ec53842_526_1_2912

private theorem ec53842_526_1_3703 :
    @LE.le Real Real.instLE ec53842_526_1_3673 ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.reflex ec53842_526_1_3673

private theorem ec53842_526_1_3728 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE x ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_3673

private theorem ec53842_526_1_3769 :
    ∀ (x y : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope x y) ec53842_526_1_3673 → @LE.le Real Real.instLE y ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_3673

private theorem ec53842_526_1_3784 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) n (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideTail Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3793 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673

private theorem ec53842_526_1_3794 :
    ∀ (n : Nat) (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 n x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.wideHead Bool.false ec53842_526_1_3673

private theorem ec53842_526_1_3799 :
    ∀ (x : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) x) ec53842_526_1_3673 → And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) x) ec53842_526_1_3673) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) ec53842_526_1_3673) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costSpecs ec53842_526_1_3673 (nat_lit 1048576)

private theorem ec53842_526_1_3812 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 1)

private theorem ec53842_526_1_3828 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 1)

private theorem ec53842_526_1_3831 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 2)

private theorem ec53842_526_1_3834 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 0)

private theorem ec53842_526_1_3835 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 3)

private theorem ec53842_526_1_3843 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) x → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false x) :=
  ec53842_526_1_3784 (nat_lit 0)

private theorem ec53842_526_1_3844 :
    @LE.le Real Real.instLE ec53842_526_1_515 ec53842_526_1_1576 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_1576 ec53842_526_1_515 ec53842_526_1_2354

private theorem ec53842_526_1_3864 :
    ∀ (x : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) x → @LT.lt Real Real.instLT ec53842_526_1_3673 x :=
  ec53842_526_1_3794 (nat_lit 2)

private theorem ec53842_526_1_4020 :
    ∀ (c : Real), @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 → @LT.lt Real Real.instLT ec53842_526_1_3673 c → @LT.lt Real Real.instLT ec53842_526_1_537 c :=
  ec53842_526_1_713 ec53842_526_1_3673

private theorem ec53842_526_1_4432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_222 ec53842_526_1_4236 :=
  ec53842_526_1_412 ec53842_526_1_4236

private theorem ec53842_526_1_4438 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_222 d) :=
  ec53842_526_1_381 ec53842_526_1_4236

private theorem ec53842_526_1_4462 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_222 d) :=
  ec53842_526_1_370 ec53842_526_1_4236

private theorem ec53842_526_1_4492 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4251

private theorem ec53842_526_1_4493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4251

private theorem ec53842_526_1_4501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_369 ec53842_526_1_4251 :=
  ec53842_526_1_751 ec53842_526_1_4251

private theorem ec53842_526_1_4522 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 d t :=
  ec53842_526_1_595 ec53842_526_1_4251

private theorem ec53842_526_1_4534 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4515

private theorem ec53842_526_1_4537 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4515 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4515 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4515

private theorem ec53842_526_1_4586 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_899 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294

private theorem ec53842_526_1_4936 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_2361 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_2361 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815

private theorem ec53842_526_1_4947 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_369 ec53842_526_1_4829 :=
  ec53842_526_1_751 ec53842_526_1_4829

private theorem ec53842_526_1_4958 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 d t :=
  ec53842_526_1_595 ec53842_526_1_4829

private theorem ec53842_526_1_4967 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_369 d) :=
  ec53842_526_1_624 ec53842_526_1_4829

private theorem ec53842_526_1_4972 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_369 d) :=
  ec53842_526_1_602 ec53842_526_1_4829

private theorem ec53842_526_1_4980 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4952

private theorem ec53842_526_1_4985 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec53842_526_1_4952 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec53842_526_1_4952 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4952

private theorem ec53842_526_1_5108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_186 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_926 :=
  ec53842_526_1_462 ec53842_526_1_2687 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055

private theorem ec53842_526_1_5185 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_908 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155

private theorem ec53842_526_1_5191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_969 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145

private theorem ec53842_526_1_5193 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_898 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165

private theorem ec53842_526_1_5354 :
    ∀ (i : Nat), ec53842_526_1_4005 i → ec53842_526_1_4005 i :=
  @ec53842_526_1_262 ec53842_526_1_4005 ec53842_526_1_4189

private theorem ec53842_526_1_5375 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_2272 :=
  (ec53842_526_1_2436 ec53842_526_1_1576 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1

private theorem ec53842_526_1_5432 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_3269 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538

private theorem ec53842_526_1_5588 :
    @LE.le Real Real.instLE ec53842_526_1_3282 ec53842_526_1_3673 :=
  ec53842_526_1_3769 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703

private theorem ec53842_526_1_5631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_218 (nat_lit 1)) :=
  ec53842_526_1_3156 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191

private theorem ec53842_526_1_5854 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4194308) ec53842_526_1_222 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_1009 :=
  ec53842_526_1_477 ec53842_526_1_4236 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432

private theorem ec53842_526_1_5872 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4522 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501

private theorem ec53842_526_1_6052 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_213 ec53842_526_1_2678 :=
  ec53842_526_1_4958 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947

private theorem ec53842_526_1_6097 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4251 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4522 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872

private theorem ec53842_526_1_6101 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1576) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1576 (ec53842_526_1_3728 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6110 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_1804) ec53842_526_1_3673 :=
  (ec53842_526_1_3799 ec53842_526_1_1804 (ec53842_526_1_3769 ec53842_526_1_1675 ec53842_526_1_1989 ec53842_526_1_5588)).1

private theorem ec53842_526_1_6187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12582916) ec53842_526_1_369 ec53842_526_1_4829 ec53842_526_1_52 ec53842_526_1_844 :=
  ec53842_526_1_4958 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052

private theorem ec53842_526_1_6295 :
    @LE.le Real Real.instLE ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8) ec53842_526_1_270 ec53842_526_1_1825 (Nat.add ec53842_526_1_1463 ec53842_526_1_682) ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_357 ec53842_526_1_58) (nat_lit 0) (ec53842_526_1_2350 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2426 (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2306 ec53842_526_1_1463 ec53842_526_1_682 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2306 ec53842_526_1_335 ec53842_526_1_563 ec53842_526_1_408 ec53842_526_1_649 (ec53842_526_1_2350 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) (ec53842_526_1_2353 ec53842_526_1_58 ec53842_526_1_563 ec53842_526_1_899 ec53842_526_1_2294) ec53842_526_1_2912) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2306 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_490 ec53842_526_1_2426 (ec53842_526_1_2353 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) ec53842_526_1_4586) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_6331 :
    @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec53842_526_1_306 ec53842_526_1_2741 (Nat.add ec53842_526_1_925 ec53842_526_1_728) ec53842_526_1_1786 ec53842_526_1_505 (Nat.mul (nat_lit 10) ec53842_526_1_670) (Nat.mul (nat_lit 7) ec53842_526_1_482) (ec53842_526_1_3209 ec53842_526_1_1638 ec53842_526_1_670 (nat_lit 10) (ec53842_526_1_3142 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3254 ec53842_526_1_335 ec53842_526_1_482 (nat_lit 7) (ec53842_526_1_3154 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) (nat_lit 9) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3152 ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_925 ec53842_526_1_728 (ec53842_526_1_3254 ec53842_526_1_1638 ec53842_526_1_651 (nat_lit 100) (ec53842_526_1_3154 ec53842_526_1_1 ec53842_526_1_1638 ec53842_526_1_908 ec53842_526_1_3155)) (ec53842_526_1_3209 ec53842_526_1_335 ec53842_526_1_385 (nat_lit 70) (ec53842_526_1_3142 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec53842_526_1_5185)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec53842_526_1_6332 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (ec53842_526_1_367 ec53842_526_1_2361 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1329 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_2812) (ec53842_526_1_2795 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_2812 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_2812 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_2812 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_2812) (ec53842_526_1_2808 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_2812 ec53842_526_1_512 ec53842_526_1_1329 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_2812 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_2795 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_4936)) (ec53842_526_1_2808 ec53842_526_1_130 ec53842_526_1_1329 ec53842_526_1_1009 ec53842_526_1_2815) (ec53842_526_1_1435 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1)))

private theorem ec53842_526_1_6338 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 :=
  ec53842_526_1_420 ec53842_526_1_2687 (Nat.add ec53842_526_1_1044 ec53842_526_1_1525) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 (nat_lit 0) ec53842_526_1_730 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3044) (ec53842_526_1_3045 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3044 ec53842_526_1_1044 ec53842_526_1_1525 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3044 ec53842_526_1_653 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3044 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_457 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3044) (ec53842_526_1_3056 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec53842_526_1_3044 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_661 ec53842_526_1_752 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3044 ec53842_526_1_335 ec53842_526_1_418 (nat_lit 2) (ec53842_526_1_3045 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec53842_526_1_5108)) (ec53842_526_1_3056 ec53842_526_1_94 ec53842_526_1_1576 ec53842_526_1_926 ec53842_526_1_3055) ec53842_526_1_2354))

private theorem ec53842_526_1_6342 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 676) ec53842_526_1_214 ec53842_526_1_2717 (Nat.add ec53842_526_1_1028 ec53842_526_1_1618) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 (nat_lit 0) (ec53842_526_1_362 ec53842_526_1_149) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3150) (ec53842_526_1_3148 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3150 ec53842_526_1_1028 ec53842_526_1_1618 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3150 ec53842_526_1_693 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3150 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_368 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3150) (ec53842_526_1_3162 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3150 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_743 ec53842_526_1_843 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3150 ec53842_526_1_335 ec53842_526_1_417 (nat_lit 69) (ec53842_526_1_3148 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec53842_526_1_5193)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3150 ec53842_526_1_1638 ec53842_526_1_748 (nat_lit 100) (ec53842_526_1_3162 ec53842_526_1_149 ec53842_526_1_1638 ec53842_526_1_898 ec53842_526_1_3165)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1))

private theorem ec53842_526_1_6344 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1638 ec53842_526_1_6342

private theorem ec53842_526_1_6359 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (ec53842_526_1_367 ec53842_526_1_3269 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_2272 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_3583) (ec53842_526_1_3564 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3583 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_3583 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_3583 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3583) (ec53842_526_1_3562 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_3583 ec53842_526_1_512 ec53842_526_1_2272 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_3583 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_3564 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5432)) (ec53842_526_1_3562 ec53842_526_1_130 ec53842_526_1_2272 ec53842_526_1_1009 ec53842_526_1_3538) (ec53842_526_1_2436 ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeLeft ec53842_526_1_2272 ec53842_526_1_539 ec53842_526_1_1675 ec53842_526_1_2396)).1)))

private theorem ec53842_526_1_6360 :
    @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec53842_526_1_1638) :=
  ec53842_526_1_318 ec53842_526_1_335 ec53842_526_1_1638 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1352) ec53842_526_1_218 ec53842_526_1_2745 (Nat.add ec53842_526_1_1861 ec53842_526_1_1039) ec53842_526_1_335 ec53842_526_1_1778 ec53842_526_1_466 (Nat.mul (nat_lit 2) ec53842_526_1_708) ec53842_526_1_5631 (ec53842_526_1_3190 ec53842_526_1_1638 ec53842_526_1_708 (nat_lit 2) (ec53842_526_1_3153 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) (nat_lit 99) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_3141 ec53842_526_1_1861 ec53842_526_1_1039 Bool.true Bool.true (ec53842_526_1_3196 ec53842_526_1_1648 Bool.true (nat_lit 1) (ec53842_526_1_3244 ec53842_526_1_561 ec53842_526_1_1818 ec53842_526_1_629 ec53842_526_1_1003 (ec53842_526_1_3190 ec53842_526_1_335 ec53842_526_1_437 (nat_lit 69) (ec53842_526_1_3153 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352)) ec53842_526_1_5191)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_3141 ec53842_526_1_1638 ec53842_526_1_600 (nat_lit 100) (ec53842_526_1_3156 ec53842_526_1_15 ec53842_526_1_1638 ec53842_526_1_969 ec53842_526_1_3145)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec53842_526_1_3196 ec53842_526_1_674 Bool.true (nat_lit 37) (ec53842_526_1_3244 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_466 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_3141) ec53842_526_1_5631 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec53842_526_1_6377 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (ec53842_526_1_367 ec53842_526_1_4236 ec53842_526_1_2437 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_3673 (nat_lit 0) ec53842_526_1_604 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec53842_526_1_4428) (ec53842_526_1_4438 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4428 ec53842_526_1_1032 ec53842_526_1_1550 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4428 ec53842_526_1_589 Bool.true (nat_lit 1048575) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec53842_526_1_4428 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec53842_526_1_4428) (ec53842_526_1_4462 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec53842_526_1_4428 ec53842_526_1_512 ec53842_526_1_3673 ec53842_526_1_598 ec53842_526_1_592 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec53842_526_1_4428 ec53842_526_1_335 ec53842_526_1_492 (nat_lit 1048576) (ec53842_526_1_4438 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308)) ec53842_526_1_5854)) (ec53842_526_1_4462 ec53842_526_1_130 ec53842_526_1_3673 ec53842_526_1_1009 ec53842_526_1_4432) (ec53842_526_1_3799 ec53842_526_1_335 (ec53842_526_1_3728 ec53842_526_1_539 ec53842_526_1_3282 ec53842_526_1_3703)).1)))

private theorem ec53842_526_1_6386 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_2272 :=
  ec53842_526_1_637 ec53842_526_1_4251 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_2272 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4515 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4493 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4492 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4515 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4515 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4537 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4534 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4492 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6097)) (ec53842_526_1_4493 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872) ec53842_526_1_3844)) (ec53842_526_1_4537 ec53842_526_1_1644 ec53842_526_1_2272 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4534 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4492 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_5872)) (ec53842_526_1_4493 ec53842_526_1_213 ec53842_526_1_2272 ec53842_526_1_2678 ec53842_526_1_4501) ec53842_526_1_5375))

private theorem ec53842_526_1_6388 :
    @LE.le Real Real.instLE ec53842_526_1_537 ec53842_526_1_3673 :=
  ec53842_526_1_637 ec53842_526_1_4829 ec53842_526_1_3594 ec53842_526_1_537 ec53842_526_1_3673 ec53842_526_1_864 ec53842_526_1_1120 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec53842_526_1_4952 ec53842_526_1_335 ec53842_526_1_709 (nat_lit 2097152) (ec53842_526_1_4972 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4967 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec53842_526_1_4952 ec53842_526_1_1997 ec53842_526_1_2115 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec53842_526_1_4952 ec53842_526_1_1757 Bool.false (nat_lit 1048575) (ec53842_526_1_4985 ec53842_526_1_515 ec53842_526_1_1576 ec53842_526_1_936 ec53842_526_1_1025 (ec53842_526_1_4980 ec53842_526_1_335 ec53842_526_1_603 (nat_lit 2) (ec53842_526_1_4967 (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916)) ec53842_526_1_6187)) (ec53842_526_1_4972 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052) ec53842_526_1_3844)) (ec53842_526_1_4985 ec53842_526_1_1644 ec53842_526_1_3673 ec53842_526_1_1149 ec53842_526_1_1093 (ec53842_526_1_4980 ec53842_526_1_1576 ec53842_526_1_818 (nat_lit 1048576) (ec53842_526_1_4967 ec53842_526_1_52 ec53842_526_1_1576 ec53842_526_1_844 ec53842_526_1_6052)) (ec53842_526_1_4972 ec53842_526_1_213 ec53842_526_1_3673 ec53842_526_1_2678 ec53842_526_1_4947) ec53842_526_1_6101))

private theorem ec53842_526_1_6426 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3835 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6430 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_140 s)

private theorem ec53842_526_1_6435 :
    ∀ (s n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_140 s)

private theorem ec53842_526_1_6437 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_228)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_228) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_228

private theorem ec53842_526_1_6438 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) s ec53842_526_1_272)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow s ec53842_526_1_272

private theorem ec53842_526_1_6443 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_2410 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_2410 s)

private theorem ec53842_526_1_6450 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3831 (ec53842_526_1_140 s)

private theorem ec53842_526_1_6458 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_233 ec53842_526_1_6006 (ec53842_526_1_4754 (ec53842_526_1_271 ec53842_526_1_3372 ec53842_526_1_3655))) (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352))) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.1.2

private theorem ec53842_526_1_6460 :
    ∀ (s n : Nat) (x y : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) x) y → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) x)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast n) y) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec53842_526_1_140 s)

private theorem ec53842_526_1_6466 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_4751 ec53842_526_1_4657) (ec53842_526_1_4751 ec53842_526_1_5352)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6458 s genericMarker).2

private theorem ec53842_526_1_6468 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53842_526_1_140 s)

private theorem ec53842_526_1_6474 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_4751 ec53842_526_1_5352) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ (ec53842_526_1_6466 s genericMarker).2

private theorem ec53842_526_1_6476 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_140 s) ec53842_526_1_6377

private theorem ec53842_526_1_6487 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.predicate Nat ec53842_526_1_64 (ec53842_526_1_233 (ec53842_526_1_271 ec53842_526_1_1809 ec53842_526_1_2188) (ec53842_526_1_271 ec53842_526_1_1771 ec53842_526_1_2160)) s :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ genericMarker.1.2.2.1.1.1

private theorem ec53842_526_1_6494 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 3) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 3) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6505 :
    ∀ (s : Nat), ec53842_526_1_2796 s → ec53842_526_1_2796 s :=
  fun (s : Nat) ↦ @ec53842_526_1_262 ec53842_526_1_2796 ec53842_526_1_3143 s

private theorem ec53842_526_1_6506 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6436 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6436 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6436 s)

private theorem ec53842_526_1_6507 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (@Fintype.card b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ @Fintype.card_pos b inst inst_1

private theorem ec53842_526_1_6508 :
    ∀ (s : Nat), ec53842_526_1_2528 (ec53842_526_1_140 s) → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_2528 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6512 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_140 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_140 s) ec53842_526_1_6359

private theorem ec53842_526_1_6520 :
    ∀ (s : Nat), ec53842_526_1_3857 (ec53842_526_1_140 s) → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) ↦ @id (ec53842_526_1_3857 (ec53842_526_1_140 s))

private theorem ec53842_526_1_6525 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_140 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 2) (ec53842_526_1_140 s)

private theorem ec53842_526_1_6539 :
    ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero B :=
  fun (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_533 B OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hB

private theorem ec53842_526_1_6540 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_1576 s

private theorem ec53842_526_1_6541 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) ec53842_526_1_234 (ec53842_526_1_6456 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_312 (ec53842_526_1_6456 s)

private theorem ec53842_526_1_6543 :
    ∀ (s n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec53842_526_1_140 s)

private theorem ec53842_526_1_6545 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1576 → @LE.le Real Real.instLE ec53842_526_1_1576 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6540 s).2

private theorem ec53842_526_1_6548 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_520 → @LE.le Real Real.instLE ec53842_526_1_520 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_765 (ec53842_526_1_6436 s)).2

private theorem ec53842_526_1_6549 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_506 → @LE.le Real Real.instLE ec53842_526_1_506 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast s) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false ec53842_526_1_506 s).2

private theorem ec53842_526_1_6555 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_1604 s) → @LE.le Real Real.instLE (ec53842_526_1_1604 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_1604 s) B

private theorem ec53842_526_1_6560 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6473 s) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6473 s) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6473 s)

private theorem ec53842_526_1_6565 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3828 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6566 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6479 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6479 s))) (ec53842_526_1_6479 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6479 s)

private theorem ec53842_526_1_6570 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_1638 → @LE.le Real Real.instLE ec53842_526_1_1638 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LE.le Real Real.instLE (ec53842_526_1_6472 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s)))))))))))))) :=
  fun (s : Nat) ↦ ec53842_526_1_1781 (ec53842_526_1_6472 s)

private theorem ec53842_526_1_6571 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6496 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6496 s)

private theorem ec53842_526_1_6581 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3864 (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6582 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_140 s) ec53842_526_1_786

private theorem ec53842_526_1_6590 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s))) :=
  fun (s : Nat) ↦ ec53842_526_1_659 (ec53842_526_1_6456 s) ec53842_526_1_784

private theorem ec53842_526_1_6595 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6535 s)

private theorem ec53842_526_1_6604 :
    ∀ (s : Nat) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6502 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6502 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) y) :=
  fun (s : Nat) ↦ ec53842_526_1_316 (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6605 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6502 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6502 s)

private theorem ec53842_526_1_6614 :
    ∀ (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec53842_526_1_244 (ec53842_526_1_6459 b inst))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast ec53842_526_1_244) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst))) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul ec53842_526_1_244 (ec53842_526_1_6459 b inst)

private theorem ec53842_526_1_6618 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6502 s))) (ec53842_526_1_6502 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6605 s).2

private theorem ec53842_526_1_6619 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6496 s))) (ec53842_526_1_6496 s) :=
  fun (s : Nat) ↦ (ec53842_526_1_6571 s).2

private theorem ec53842_526_1_6620 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_506 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_506)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6549 s).2.1

private theorem ec53842_526_1_6621 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6456 s))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6456 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6590 s).2

private theorem ec53842_526_1_6622 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_1576 s)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast s) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1576)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6545 s).2.1

private theorem ec53842_526_1_6624 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).1

private theorem ec53842_526_1_6625 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec53842_526_1_520 (ec53842_526_1_6436 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6436 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_520)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6548 s).2.1

private theorem ec53842_526_1_6626 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6595 s).1

private theorem ec53842_526_1_6645 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec53842_526_1_251 p) (ec53842_526_1_6449 s))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow (ec53842_526_1_251 p) (ec53842_526_1_6449 s)

private theorem ec53842_526_1_6651 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6656 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6459 b inst)) (@Nat.cast Real Real.instNatCast s) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe (ec53842_526_1_6459 b inst) s hb

private theorem ec53842_526_1_6660 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 1) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6523 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 1) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6684 :
    ∀ (s : Nat), @Eq Real (@Nat.cast Real Real.instNatCast (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec53842_526_1_6535 s) ec53842_526_1_259)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast (ec53842_526_1_6535 s)) (@Nat.cast Real Real.instNatCast ec53842_526_1_259)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_add (ec53842_526_1_6535 s) ec53842_526_1_259

private theorem ec53842_526_1_6692 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6593 s))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec53842_526_1_6593 s))) (ec53842_526_1_6593 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec53842_526_1_6593 s)

private theorem ec53842_526_1_6696 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 2) (ec53842_526_1_6523 s)

private theorem ec53842_526_1_6697 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6523 s) ec53842_526_1_6359

private theorem ec53842_526_1_6709 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6522 s)

private theorem ec53842_526_1_6740 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6523 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6523 s) ec53842_526_1_6377

private theorem ec53842_526_1_6742 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec53842_526_1_6593 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6692 s).1

private theorem ec53842_526_1_6745 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6472 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).1 ec53842_526_1_6342

private theorem ec53842_526_1_6758 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6522 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6522 s)).2.1

private theorem ec53842_526_1_6767 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_3843 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6782 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3812 (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6785 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6523 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6523 s)).2.1

private theorem ec53842_526_1_6788 :
    ∀ (s : Nat), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6586 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (@LE.le Real Real.instLE (ec53842_526_1_6586 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_6586 s)

private theorem ec53842_526_1_6800 :
    ∀ (s : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec53842_526_1_786 → @LE.le Real Real.instLE ec53842_526_1_786 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786))))))))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6582 s).2.2.2.2

private theorem ec53842_526_1_6809 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_6586 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6586 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6788 s).1

private theorem ec53842_526_1_6811 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6589 s) → @LE.le Real Real.instLE (ec53842_526_1_6589 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) B → @LE.le Real Real.instLE B (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6589 s) B

private theorem ec53842_526_1_6818 :
    ∀ (s : Nat) (p : Nat.Primes) (a b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) b)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6824 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 1) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6831 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6647 s)

private theorem ec53842_526_1_6839 :
    ∀ (s : Nat) (p : Nat.Primes) (y a b c : Real), @Eq Real (ec53842_526_1_6764 s p) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) c :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6843 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6726 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_2435 (nat_lit 0) (ec53842_526_1_6726 s)

private theorem ec53842_526_1_6846 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6764 s p) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6850 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6726 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec53842_526_1_335)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6726 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec53842_526_1_335) :=
  fun (s : Nat) ↦ ec53842_526_1_322 (ec53842_526_1_6726 s) ec53842_526_1_335

private theorem ec53842_526_1_6859 :
    ∀ (s : Nat), (@LE.le Real Real.instLE (ec53842_526_1_6726 s) ec53842_526_1_543 → False) → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6726 s) ec53842_526_1_543

private theorem ec53842_526_1_6869 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2441 (ec53842_526_1_6726 s) ec53842_526_1_6359

private theorem ec53842_526_1_6872 :
    ∀ (p : Nat.Primes), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast ec53842_526_1_234) (@Nat.cast Real Real.instNatCast (ec53842_526_1_251 p)) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_320 (ec53842_526_1_251 p) (@Nat.Prime.two_le (ec53842_526_1_251 p) (ec53842_526_1_273 p))

private theorem ec53842_526_1_6889 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6726 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6726 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3793 (ec53842_526_1_6726 s) ec53842_526_1_6377

private theorem ec53842_526_1_6897 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_225 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6898 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_307 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6901 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_272 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6903 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6444 p)))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6444 p) → @LE.le Real Real.instLE (ec53842_526_1_6444 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6449 s)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.pow_rules Bool.false (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)).2

private theorem ec53842_526_1_6904 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LE.le Real Real.instLE (ec53842_526_1_140 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_295 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_6910 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_3834 (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6928 :
    ∀ (s : Nat) (B y : Real), @LT.lt Real Real.instLT (ec53842_526_1_6750 s B) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6750 s B)

private theorem ec53842_526_1_6934 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).1

private theorem ec53842_526_1_6938 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6524 b inst)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6514 s))) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6524 b inst) (ec53842_526_1_6514 s)

private theorem ec53842_526_1_6941 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).1

private theorem ec53842_526_1_6948 :
    ∀ (s : Nat) (p : Nat.Primes) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6764 s p)

private theorem ec53842_526_1_6954 :
    ∀ (s : Nat) (p : Nat.Primes) (b c : Real), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_335 b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) ec53842_526_1_335) b) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) c) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec53842_526_1_6764 s p) ec53842_526_1_335

private theorem ec53842_526_1_6957 :
    ∀ (s : Nat), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6647 s) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6647 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6647 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6647 s)).2.1

private theorem ec53842_526_1_6959 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_295)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6904 s).2.1

private theorem ec53842_526_1_6961 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_272)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_272 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6901 s).2.1

private theorem ec53842_526_1_6963 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_307)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6898 s).2.1

private theorem ec53842_526_1_6964 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_225)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6897 s).2.1

private theorem ec53842_526_1_6965 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_228)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6468 s ec53842_526_1_228 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6966 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_140 s) ec53842_526_1_220)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6543 s ec53842_526_1_220 (@Eq.refl Bool Bool.true)).2.2.1

private theorem ec53842_526_1_6975 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 0) (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2442 (nat_lit 0) (ec53842_526_1_6814 s)

private theorem ec53842_526_1_6984 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_2272 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_2898 (ec53842_526_1_6814 s) ec53842_526_1_6386

private theorem ec53842_526_1_7000 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (ec53842_526_1_140 (ec53842_526_1_6514 s)) :=
  fun (s : Nat) ↦ @ec53842_526_1_80 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s) (ec53842_526_1_6514 s) ec53842_526_1_140 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s)

private theorem ec53842_526_1_7008 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6814 s) → @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_4020 (ec53842_526_1_6814 s) ec53842_526_1_6388

private theorem ec53842_526_1_7028 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_140 s) ec53842_526_1_786)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_786)) :=
  fun (s : Nat) ↦ (ec53842_526_1_6800 s).2.2.2.2.2.2.1

private theorem ec53842_526_1_7033 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_3857 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6520 s (ec53842_526_1_5354 s (ec53842_526_1_6474 s genericMarker).2)

private theorem ec53842_526_1_7035 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_6570 s).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7040 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_6447 p (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s)) (ec53842_526_1_6447 p (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_71 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits s) (ec53842_526_1_6449 s) (ec53842_526_1_6447 p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.digits_def s)

private theorem ec53842_526_1_7049 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) → @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6513 s) (ec53842_526_1_6602 s)

private theorem ec53842_526_1_7056 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_2410 s) → @LE.le Real Real.instLE (ec53842_526_1_2410 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6761 s p) → @LE.le Real Real.instLE (ec53842_526_1_6761 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_2410 s) (ec53842_526_1_6761 s p)

private theorem ec53842_526_1_7064 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_652 (ec53842_526_1_6990 s) :=
  fun (s : Nat) ↦ ec53842_526_1_792 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7067 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_915 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7072 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 d) :=
  fun (s : Nat) ↦ ec53842_526_1_989 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7073 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_886 (ec53842_526_1_6990 s)

private theorem ec53842_526_1_7075 :
    ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_560 (ec53842_526_1_6519 b inst)) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) :=
  fun (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec53842_526_1_560 (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_244)

private theorem ec53842_526_1_7078 :
    ∀ (s : Nat), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6602 s) → @LE.le Real Real.instLE (ec53842_526_1_6602 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec53842_526_1_6602 s) ec53842_526_1_198 (@Eq.refl Bool Bool.true)).2

private theorem ec53842_526_1_7081 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7085 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7098 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7110 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7133 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7052 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7052 s)

private theorem ec53842_526_1_7137 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6602 s) ec53842_526_1_198)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s))) :=
  fun (s : Nat) ↦ (ec53842_526_1_7078 s).2.1

private theorem ec53842_526_1_7138 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ec53842_526_1_2528 (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6508 s (ec53842_526_1_6505 s (ec53842_526_1_6474 s genericMarker).1)

private theorem ec53842_526_1_7150 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (@Nat.cast Real Real.instNatCast (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6719 s p)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_6725 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_mul (ec53842_526_1_6719 s p) (ec53842_526_1_6725 s)

private theorem ec53842_526_1_7160 :
    ∀ (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6444 p) :=
  fun (p : Nat.Primes) ↦ ec53842_526_1_1679 (ec53842_526_1_6444 p) ec53842_526_1_6338 (ec53842_526_1_6872 p)

private theorem ec53842_526_1_7175 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6450 s (ec53842_526_1_7033 s genericMarker)

private theorem ec53842_526_1_7179 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6480 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6480 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec53842_526_1_6480 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_228 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5000))).1

private theorem ec53842_526_1_7193 :
    ∀ (s : Nat), @LE.le Real Real.instLE (ec53842_526_1_6513 s) (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7214 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_7153 s p)).1

private theorem ec53842_526_1_7222 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6526 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s)

private theorem ec53842_526_1_7228 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6750 s B) → @LE.le Real Real.instLE (ec53842_526_1_6750 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6695 s) → @LE.le Real Real.instLE (ec53842_526_1_6695 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)

private theorem ec53842_526_1_7254 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2355 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 9)) ec53842_526_1_2355) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_2355 Bool.true (nat_lit 9)

private theorem ec53842_526_1_7256 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6602 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6513 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6602 s) (ec53842_526_1_6513 s) (ec53842_526_1_6541 s)

private theorem ec53842_526_1_7264 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).1 ((ec53842_526_1_6549 s).1 ec53842_526_1_6338) (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7279 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6764 s p) → @LE.le Real Real.instLE (ec53842_526_1_6764 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6747 s) → @LE.le Real Real.instLE (ec53842_526_1_6747 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s)))))))))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_6948 s p (ec53842_526_1_6747 s)

private theorem ec53842_526_1_7284 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_685 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7286 :
    ∀ (s : Nat) (p : Nat.Primes), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (And (@LT.lt Real Real.instLT (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7187 s p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (@LE.le Real Real.instLE (ec53842_526_1_7187 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.false (ec53842_526_1_7187 s p)

private theorem ec53842_526_1_7292 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_2562 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_1368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_2562 ec53842_526_1_1368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_2562 ec53842_526_1_1368 Bool.true Bool.true

private theorem ec53842_526_1_7305 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) d t :=
  fun (s : Nat) ↦ ec53842_526_1_755 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7318 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 d) :=
  fun (s : Nat) ↦ ec53842_526_1_754 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7320 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_464 (ec53842_526_1_7220 s) :=
  fun (s : Nat) ↦ ec53842_526_1_631 (ec53842_526_1_7220 s)

private theorem ec53842_526_1_7324 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).1

private theorem ec53842_526_1_7329 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 2) (ec53842_526_1_140 s) (@id (ec53842_526_1_1513 (ec53842_526_1_140 s)) (@ec53842_526_1_262 ec53842_526_1_1809 ec53842_526_1_2188 s (ec53842_526_1_6487 s genericMarker).1))

private theorem ec53842_526_1_7333 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_140 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6525 s (ec53842_526_1_7138 s genericMarker)

private theorem ec53842_526_1_7339 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7354 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7357 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7277 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7361 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7277 s)

private theorem ec53842_526_1_7362 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6476 s (ec53842_526_1_6426 s (ec53842_526_1_7033 s genericMarker))

private theorem ec53842_526_1_7370 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).1 (ec53842_526_1_6605 s).1 (ec53842_526_1_6539 B hB)

private theorem ec53842_526_1_7384 :
    ∀ (s : Nat), (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → @LE.le Real Real.instLE (ec53842_526_1_6814 s) ec53842_526_1_2433) → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543 → False :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6726 s) ec53842_526_1_543) (ec53842_526_1_6814 s) ec53842_526_1_2433

private theorem ec53842_526_1_7391 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_3673 (ec53842_526_1_6523 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6581 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7398 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_3673 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6565 s (ec53842_526_1_7175 s genericMarker)

private theorem ec53842_526_1_7456 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)

private theorem ec53842_526_1_7479 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6512 s (ec53842_526_1_6494 s (ec53842_526_1_7138 s genericMarker))

private theorem ec53842_526_1_7499 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6764 s p) (ec53842_526_1_6747 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6747 s))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7279 s p).2.2.2.2.2.2.2.2.2.2.1

private theorem ec53842_526_1_7503 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6451 s B) (ec53842_526_1_6664 s B) :=
  fun (s : Nat) (B : Real) ↦ @ec53842_526_1_29 (ec53842_526_1_6451 s) (ec53842_526_1_6664 s) (@ec53842_526_1_170 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) (ec53842_526_1_6589 s) ec53842_526_1_473 (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision_def s)) B

private theorem ec53842_526_1_7509 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec53842_526_1_6444 p) (ec53842_526_1_6449 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_6903 s p).1 (ec53842_526_1_7160 p)

private theorem ec53842_526_1_7512 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6764 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6761 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6645 s p)

private theorem ec53842_526_1_7523 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false ec53842_526_1_2272 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6660 s (ec53842_526_1_7333 s genericMarker)

private theorem ec53842_526_1_7525 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.true ec53842_526_1_1329 (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec53842_526_1_6522 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_1393 (nat_lit 1) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)

private theorem ec53842_526_1_7554 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6678 s)).2.1 ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6473 s) ec53842_526_1_780).2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec53842_526_1_6436 s)).1 ec53842_526_1_6344)

private theorem ec53842_526_1_7598 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_1604 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_1604 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6555 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7264 s B hB)

private theorem ec53842_526_1_7604 :
    ∀ (b : Type) (inst : Fintype b), Nonempty b → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6519 b inst) :=
  fun (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_558 (ec53842_526_1_6519 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec53842_526_1_558 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear ec53842_526_1_558 ec53842_526_1_335 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec53842_526_1_303))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt ec53842_526_1_303 (ec53842_526_1_6459 b inst) (ec53842_526_1_6507 b inst inst_1)).1

private theorem ec53842_526_1_7631 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7633 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_612 (ec53842_526_1_7601 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7636 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7637 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1204090116336170658072626156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1204090116336170658072626156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1204090116336170658072626156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_612 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)

private theorem ec53842_526_1_7644 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7649 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6996 s p) → @LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)).2.2.2.2.2.2

private theorem ec53842_526_1_7651 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7652 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7632 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7655 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7632 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7632 s)

private theorem ec53842_526_1_7658 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6602 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7049 s (ec53842_526_1_6590 s).1 (ec53842_526_1_7193 s)

private theorem ec53842_526_1_7660 :
    ∀ (s : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6526 s) (ec53842_526_1_6607 s) ((ec53842_526_1_6548 s).1 ec53842_526_1_6338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6607 s) (ec53842_526_1_6526 s) (ec53842_526_1_6506 s))

private theorem ec53842_526_1_7669 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6589 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_6811 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7370 s B hB)

private theorem ec53842_526_1_7670 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_374 ec53842_526_1_3519 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)

private theorem ec53842_526_1_7672 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6501 s ec53842_526_1_198) (ec53842_526_1_6639 s ec53842_526_1_198) :=
  fun (s : Nat) ↦ @ec53842_526_1_42 (ec53842_526_1_6501 s) (ec53842_526_1_6639 s) (@ec53842_526_1_184 (ec53842_526_1_6457 s) (ec53842_526_1_6602 s) ec53842_526_1_1034 (ec53842_526_1_7000 s)) ec53842_526_1_198

private theorem ec53842_526_1_7677 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec53842_526_1_7187 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ (ec53842_526_1_7286 s p).2.2.2.1 (ec53842_526_1_7214 s p)

private theorem ec53842_526_1_7699 :
    ∀ (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6776 s p B b inst)) (ec53842_526_1_140 (ec53842_526_1_6933 s b inst)) :=
  fun (s : Nat) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) ↦ @ec53842_526_1_80 (ec53842_526_1_6776 s p B b inst) (ec53842_526_1_6933 s b inst) ec53842_526_1_140 (@ec53842_526_1_71 (ec53842_526_1_6557 s p B) (ec53842_526_1_6514 s) (ec53842_526_1_6601 b inst) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet_def s))

private theorem ec53842_526_1_7711 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6745 s (ec53842_526_1_6934 s (ec53842_526_1_7479 s genericMarker))

private theorem ec53842_526_1_7727 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6740 s (ec53842_526_1_7391 s genericMarker)))

private theorem ec53842_526_1_7735 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7740 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1116 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7742 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38685626227668133592694821200) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38685626227668133592694821200) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38685626227668133592694821200) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7753 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_1116 (ec53842_526_1_7707 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)

private theorem ec53842_526_1_7756 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7758 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7763 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7764 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7767 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7743 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7774 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7743 s)

private theorem ec53842_526_1_7800 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) ec53842_526_1_335 ec53842_526_1_1243 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7743 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1243) :=
  fun (s : Nat) ↦ ec53842_526_1_7774 s ec53842_526_1_335 ec53842_526_1_1243

private theorem ec53842_526_1_7805 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6523 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6785 s (ec53842_526_1_6651 s (ec53842_526_1_6697 s (ec53842_526_1_6696 s (ec53842_526_1_7333 s genericMarker))))

private theorem ec53842_526_1_7851 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7187 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7219 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_7187 s p) (ec53842_526_1_7219 s p) (ec53842_526_1_7150 s p)

private theorem ec53842_526_1_7854 :
    ∀ (s : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6607 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec53842_526_1_6747 s))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6607 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec53842_526_1_6747 s)) :=
  fun (s : Nat) ↦ ec53842_526_1_355 (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) (ec53842_526_1_7660 s)

private theorem ec53842_526_1_7869 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7873 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1499 (ec53842_526_1_7831 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7874 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7875 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3802825035503772799794651732738048100) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3802825035503772799794651732738048100) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3802825035503772799794651732738048100) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)

private theorem ec53842_526_1_7878 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_245 ec53842_526_1_1852 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)

private theorem ec53842_526_1_7881 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec53842_526_1_1638 (ec53842_526_1_6472 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6472 s))) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7035 s (ec53842_526_1_7711 s genericMarker)

private theorem ec53842_526_1_7884 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7888 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7889 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7892 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s)) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).1 (ec53842_526_1_7370 s B hB) ((ec53842_526_1_6788 s).2.1 (ec53842_526_1_6571 s).1)

private theorem ec53842_526_1_7896 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7897 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_186 (ec53842_526_1_6937 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7305 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)

private theorem ec53842_526_1_7898 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (ec53842_526_1_6607 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 ec53842_526_1_186) :=
  fun (s : Nat) ↦ ec53842_526_1_7284 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)

private theorem ec53842_526_1_7900 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7902 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7904 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7879 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7879 s)

private theorem ec53842_526_1_7918 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) ec53842_526_1_335 ec53842_526_1_1539 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1539) :=
  fun (s : Nat) ↦ ec53842_526_1_7902 s ec53842_526_1_335 ec53842_526_1_1539

private theorem ec53842_526_1_7921 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s)) (ec53842_526_1_6759 s p (ec53842_526_1_6725 s)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @congr Nat Nat (ec53842_526_1_422 (ec53842_526_1_6440 s p)) (ec53842_526_1_6759 s p) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra s) (ec53842_526_1_6725 s) (@congrArg Nat (Nat → Nat) (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_422 (ec53842_526_1_7040 s p)) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.extra_def s)

private theorem ec53842_526_1_7937 :
    ∀ (s : Nat) (y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (ec53842_526_1_6523 s) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_7879 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) y) (Nat.add k l) :=
  fun (s : Nat) ↦ ec53842_526_1_7884 s (ec53842_526_1_6523 s)

private theorem ec53842_526_1_8007 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_1616 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8008 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 d) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8010 :
    ∀ (s d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1148479528633897716033127401600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1148479528633897716033127401600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1148479528633897716033127401600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) d t :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8014 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1616 (ec53842_526_1_7965 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)

private theorem ec53842_526_1_8016 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8017 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s) ec53842_526_1_133 ec53842_526_1_999 :=
  fun (s : Nat) ↦ ec53842_526_1_7073 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)

private theorem ec53842_526_1_8018 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8019 :
    ∀ (s : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8021 :
    ∀ (s k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8022 :
    ∀ (s k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8023 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) Bool.true :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8024 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8026 :
    ∀ (s : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add k l) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8011 s)

private theorem ec53842_526_1_8046 :
    ∀ (s n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) ec53842_526_1_335 ec53842_526_1_1782 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_1782) :=
  fun (s : Nat) ↦ ec53842_526_1_8018 s ec53842_526_1_335 ec53842_526_1_1782

private theorem ec53842_526_1_8051 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8054 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8055 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_703 (ec53842_526_1_8020 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8056 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)

private theorem ec53842_526_1_8061 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8066 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8074 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8049 s B)

private theorem ec53842_526_1_8103 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_140 (ec53842_526_1_6425 s p)) (ec53842_526_1_140 (ec53842_526_1_7153 s p)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ @ec53842_526_1_80 (ec53842_526_1_6425 s p) (ec53842_526_1_7153 s p) ec53842_526_1_140 (ec53842_526_1_7921 s p)

private theorem ec53842_526_1_8112 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6750 s B) (ec53842_526_1_6695 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6750 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6695 s))) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ (ec53842_526_1_7228 s B).2.2.2.2.2.2.2.2.2.2.1 (ec53842_526_1_7892 s B hB)

private theorem ec53842_526_1_8171 :
    ∀ (s : Nat), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_140 s) → @LT.lt Real Real.instLT ec53842_526_1_1786 ec53842_526_1_505 → @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLt (ec53842_526_1_140 s) ec53842_526_1_1786 ec53842_526_1_505 (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) (ec53842_526_1_6460 s (nat_lit 10) ec53842_526_1_1638 (ec53842_526_1_6483 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6483 s))) (ec53842_526_1_6460 s (nat_lit 7) ec53842_526_1_335 (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6515 s) (ec53842_526_1_140 s) (ec53842_526_1_6515 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_140 s) ec53842_526_1_335 (ec53842_526_1_6515 s) ec53842_526_1_335 (ec53842_526_1_6515 s) (ec53842_526_1_6430 s) ec53842_526_1_475 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6515 s))) (ec53842_526_1_6430 s)))

private theorem ec53842_526_1_8173 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s) ec53842_526_1_94 ec53842_526_1_1205 :=
  fun (s : Nat) ↦ ec53842_526_1_7305 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)

private theorem ec53842_526_1_8174 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6747 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_464 ec53842_526_1_94) :=
  fun (s : Nat) ↦ ec53842_526_1_7318 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)

private theorem ec53842_526_1_8187 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_652 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7072 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s)

private theorem ec53842_526_1_8247 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_448 (ec53842_526_1_7349 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s)

private theorem ec53842_526_1_8263 :
    ∀ (s : Nat) (B : Real), @Eq Real (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) :=
  fun (s : Nat) (B : Real) ↦ @Eq.trans Real (ec53842_526_1_6429 s B) (ec53842_526_1_6564 s B (ec53842_526_1_6586 s)) (ec53842_526_1_7148 s B) (OAI.NumberTheory.Transcendence.LoopD.hcap_def s B) (@ec53842_526_1_29 (ec53842_526_1_6564 s B) (ec53842_526_1_6855 s B) (@ec53842_526_1_170 (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) ec53842_526_1_634 (ec53842_526_1_7503 s B)) (ec53842_526_1_6586 s))

private theorem ec53842_526_1_8362 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec53842_526_1_464 (ec53842_526_1_7220 s)) ec53842_526_1_563 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_464 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7284 s (nat_lit 1) ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8173 s)

private theorem ec53842_526_1_8561 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_939 (ec53842_526_1_7596 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)

private theorem ec53842_526_1_8590 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.mul (Nat.succ (nat_lit 20971071)) ec53842_526_1_1167) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7098 s ec53842_526_1_1167 Bool.true (nat_lit 20971071) (ec53842_526_1_7133 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_918 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7052 s)) (ec53842_526_1_8187 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec53842_526_1_8593 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8595 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_2022 (ec53842_526_1_8588 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8597 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8598 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)

private theorem ec53842_526_1_8599 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8602 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8603 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8604 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8605 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8606 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8607 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8608 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8596 s B)

private theorem ec53842_526_1_8615 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) ec53842_526_1_335 ec53842_526_1_2199 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2199) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8599 s B ec53842_526_1_335 ec53842_526_1_2199

private theorem ec53842_526_1_8620 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_246 (ec53842_526_1_6980 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s)

private theorem ec53842_526_1_8622 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 ec53842_526_1_246) :=
  fun (s : Nat) ↦ ec53842_526_1_7631 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s)

private theorem ec53842_526_1_8632 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1276 (ec53842_526_1_7689 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)

private theorem ec53842_526_1_8634 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) d t :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8636 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_2114 (ec53842_526_1_8627 s B) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8637 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8638 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)

private theorem ec53842_526_1_8639 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8641 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8642 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8643 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8644 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8645 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8646 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) Bool.false :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8647 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8633 s B)

private theorem ec53842_526_1_8651 :
    ∀ (s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) ec53842_526_1_335 ec53842_526_1_2205 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_2205) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8643 s B ec53842_526_1_335 ec53842_526_1_2205

private theorem ec53842_526_1_8657 :
    ∀ (s : Nat), @Eq Real (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) :=
  fun (s : Nat) ↦ ec53842_526_1_1706 (ec53842_526_1_6473 s) (ec53842_526_1_6472 s) (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_2155 (ec53842_526_1_6473 s)) (ec53842_526_1_6678 s) (ec53842_526_1_6798 s) (ec53842_526_1_1719 (ec53842_526_1_6473 s) ec53842_526_1_2556 (ec53842_526_1_6701 s) (ec53842_526_1_6798 s) ec53842_526_1_1711 (ec53842_526_1_6560 s) (ec53842_526_1_2134 (ec53842_526_1_6701 s) (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6701 s)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_6473 s) ec53842_526_1_1638 (ec53842_526_1_6701 s) ec53842_526_1_2556 (ec53842_526_1_6798 s) (ec53842_526_1_6560 s) ec53842_526_1_1711 (ec53842_526_1_1715 (ec53842_526_1_6701 s) ec53842_526_1_335 (ec53842_526_1_6701 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6701 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6597 s)) (ec53842_526_1_6438 s)

private theorem ec53842_526_1_8664 :
    ∀ (s : Nat), @LT.lt Real Real.instLT ec53842_526_1_537 (ec53842_526_1_6814 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_1144 ec53842_526_1_1438) Bool.true :=
  fun (s : Nat) ↦ ec53842_526_1_7133 s ec53842_526_1_537 (ec53842_526_1_6814 s) ec53842_526_1_1144 ec53842_526_1_1438 (ec53842_526_1_7085 s ec53842_526_1_335 ec53842_526_1_1012 (nat_lit 2097152) (ec53842_526_1_7067 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720)) (ec53842_526_1_8017 s))) (ec53842_526_1_7072 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s))

private theorem ec53842_526_1_8680 :
    ∀ (s : Nat), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6678 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6597 s)) :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)

private theorem ec53842_526_1_8706 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) ec53842_526_1_165 ec53842_526_1_960 :=
  fun (s : Nat) ↦ ec53842_526_1_7636 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)

private theorem ec53842_526_1_8716 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8719 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8720 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) d t :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8721 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)

private theorem ec53842_526_1_8722 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8723 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8724 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8725 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8726 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8729 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8730 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8732 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 ec53842_526_1_614) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8733 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add k l) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8734 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8718 s b inst)

private theorem ec53842_526_1_8736 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_614 (ec53842_526_1_7429 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s)

private theorem ec53842_526_1_8737 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1561 (ec53842_526_1_7893 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s)

private theorem ec53842_526_1_8770 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8054 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8771 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_455 (ec53842_526_1_7557 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)

private theorem ec53842_526_1_8795 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec53842_526_1_652 (ec53842_526_1_6990 s)) ec53842_526_1_4918 Bool.true → @LT.lt Real Real.instLT ec53842_526_1_2433 (ec53842_526_1_6814 s) :=
  fun (s : Nat) ↦ ec53842_526_1_935 (ec53842_526_1_6990 s) ec53842_526_1_4918 ec53842_526_1_2433 (ec53842_526_1_6814 s) ec53842_526_1_2300 ec53842_526_1_1406 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7052 s) ec53842_526_1_513 ec53842_526_1_1774 ec53842_526_1_1211 ec53842_526_1_1424 (ec53842_526_1_7072 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (ec53842_526_1_7081 s ec53842_526_1_1638 ec53842_526_1_1286 (nat_lit 64) (ec53842_526_1_7072 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s)))) (ec53842_526_1_7067 s ec53842_526_1_374 (ec53842_526_1_6814 s) ec53842_526_1_3519 (ec53842_526_1_7064 s)) (nat_lit 9) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_8798 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_612 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7631 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156)) (ec53842_526_1_8706 s)

private theorem ec53842_526_1_8866 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_1158 (ec53842_526_1_7574 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)

private theorem ec53842_526_1_8907 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_407 (ec53842_526_1_7020 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)

private theorem ec53842_526_1_8962 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_293 ec53842_526_1_2731 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)

private theorem ec53842_526_1_8964 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7277 s) (Nat.add ec53842_526_1_1767 ec53842_526_1_953) Bool.false :=
  fun (s : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7277 s) (ec53842_526_1_6796 s) (ec53842_526_1_6747 s) ec53842_526_1_1767 ec53842_526_1_953 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_7277 s) (ec53842_526_1_6607 s) ec53842_526_1_563 ec53842_526_1_1200 ec53842_526_1_726 (ec53842_526_1_7318 s ec53842_526_1_186 (ec53842_526_1_6607 s) (ec53842_526_1_6937 s) (ec53842_526_1_7320 s)) (ec53842_526_1_7318 s (nat_lit 1) ec53842_526_1_563 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec53842_526_1_8173 s))) (ec53842_526_1_7284 s ec53842_526_1_94 (ec53842_526_1_6747 s) ec53842_526_1_1205 (ec53842_526_1_7897 s)) (ec53842_526_1_6684 s)

private theorem ec53842_526_1_8965 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 ec53842_526_1_1400) :=
  fun (s : Nat) ↦ ec53842_526_1_8008 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s)

private theorem ec53842_526_1_8966 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1400 (ec53842_526_1_7781 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s)

private theorem ec53842_526_1_8968 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) (ec53842_526_1_6523 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 ec53842_526_1_872) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_872 (ec53842_526_1_7386 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s)

private theorem ec53842_526_1_8973 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3596 (ec53842_526_1_8969 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8976 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) d t :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8977 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8978 :
    ∀ (s : Nat) (p : Nat.Primes) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 118842243771396506396758474870001600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 118842243771396506396758474870001600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 118842243771396506396758474870001600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 d) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)

private theorem ec53842_526_1_8981 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8982 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8983 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8985 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8986 :
    ∀ (s : Nat) (p : Nat.Primes) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8987 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8988 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8989 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8990 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_203 (ec53842_526_1_6750 s B) (ec53842_526_1_7606 s B) (ec53842_526_1_8771 s B)

private theorem ec53842_526_1_8991 :
    ∀ (s : Nat) (p : Nat.Primes) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_8993 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_8979 s p)

private theorem ec53842_526_1_9007 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_335 ec53842_526_1_3735 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_526_1_335) (Nat.mul n ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p ec53842_526_1_335 ec53842_526_1_3735

private theorem ec53842_526_1_9025 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) ec53842_526_1_19 ec53842_526_1_890 :=
  fun (s : Nat) ↦ ec53842_526_1_7742 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)

private theorem ec53842_526_1_9032 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) ec53842_526_1_3446 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_7052 s) (Nat.add ec53842_526_1_3535 ec53842_526_1_3446) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) ↦ ec53842_526_1_7110 s ec53842_526_1_3535 ec53842_526_1_3446 Bool.true Bool.true (ec53842_526_1_7110 s ec53842_526_1_1514 ec53842_526_1_2568 Bool.false Bool.true (ec53842_526_1_7098 s ec53842_526_1_1349 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7052 s) ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1140 (nat_lit 0) (ec53842_526_1_7067 s ec53842_526_1_133 ec53842_526_1_513 ec53842_526_1_999 (ec53842_526_1_7878 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec53842_526_1_7052 s)) ec53842_526_1_1048)) (ec53842_526_1_7098 s ec53842_526_1_2400 Bool.true (nat_lit 63) (ec53842_526_1_7133 s ec53842_526_1_1786 ec53842_526_1_505 ec53842_526_1_1444 ec53842_526_1_1222 (ec53842_526_1_7085 s ec53842_526_1_1638 ec53842_526_1_1274 (nat_lit 10) (ec53842_526_1_7067 s ec53842_526_1_245 ec53842_526_1_1638 ec53842_526_1_1852 (ec53842_526_1_7670 s))) (ec53842_526_1_7081 s ec53842_526_1_335 ec53842_526_1_918 (nat_lit 7) (ec53842_526_1_8187 s)) ec53842_526_1_6331)))

private theorem ec53842_526_1_9043 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_718 (ec53842_526_1_7195 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)

private theorem ec53842_526_1_9047 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1964 (ec53842_526_1_8555 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)

private theorem ec53842_526_1_9049 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1116 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7735 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s)

private theorem ec53842_526_1_9057 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1256 (ec53842_526_1_7666 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s)

private theorem ec53842_526_1_9058 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8051 s B ec53842_526_1_110 (ec53842_526_1_6486 s B) (ec53842_526_1_7511 s B) (ec53842_526_1_8990 s B)

private theorem ec53842_526_1_9065 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1935 (ec53842_526_1_8614 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B)

private theorem ec53842_526_1_9066 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (ec53842_526_1_6479 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 ec53842_526_1_1935) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B)

private theorem ec53842_526_1_9068 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_427 (ec53842_526_1_7006 s) :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s)

private theorem ec53842_526_1_9111 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_282 ec53842_526_1_2747 :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)

private theorem ec53842_526_1_9115 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_1142 (ec53842_526_1_7505 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)

private theorem ec53842_526_1_9127 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) ec53842_526_1_75 ec53842_526_1_1000 :=
  fun (s : Nat) ↦ ec53842_526_1_7874 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)

private theorem ec53842_526_1_9129 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2985 (ec53842_526_1_8685 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)

private theorem ec53842_526_1_9135 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_923 (ec53842_526_1_7106 s) :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)

private theorem ec53842_526_1_9139 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1499 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_7875 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s)

private theorem ec53842_526_1_9149 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)

private theorem ec53842_526_1_9159 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_729 ec53842_526_1_4591 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)

private theorem ec53842_526_1_9172 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1807 (ec53842_526_1_8548 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)

private theorem ec53842_526_1_9180 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_419 ec53842_526_1_3533 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)

private theorem ec53842_526_1_9191 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_287 ec53842_526_1_1840 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s)

private theorem ec53842_526_1_9211 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) ec53842_526_1_125 ec53842_526_1_879 :=
  fun (s : Nat) ↦ ec53842_526_1_8010 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)

private theorem ec53842_526_1_9213 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8011 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_2109) :=
  fun (s : Nat) ↦ ec53842_526_1_8018 s ec53842_526_1_1638 ec53842_526_1_2109 (nat_lit 1) (ec53842_526_1_8008 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s))

private theorem ec53842_526_1_9217 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1647 (ec53842_526_1_8368 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1647 (ec53842_526_1_6680 s B) (ec53842_526_1_8368 s B) (ec53842_526_1_9149 s B)

private theorem ec53842_526_1_9227 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2862 (ec53842_526_1_8676 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)

private theorem ec53842_526_1_9232 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3548 (ec53842_526_1_8959 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p)

private theorem ec53842_526_1_9237 :
    ∀ (s : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_1616 (nat_lit 1)) :=
  fun (s : Nat) ↦ ec53842_526_1_8008 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600)) (ec53842_526_1_9211 s)

private theorem ec53842_526_1_9246 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1626 (ec53842_526_1_8393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)

private theorem ec53842_526_1_9256 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6889 s (ec53842_526_1_6782 s (ec53842_526_1_7398 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_7008 s (ec53842_526_1_6910 s (ec53842_526_1_6767 s (ec53842_526_1_7398 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9261 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_6859 s (ec53842_526_1_7384 s (ec53842_526_1_6850 s (ec53842_526_1_6869 s (ec53842_526_1_6824 s (ec53842_526_1_7523 s genericMarker)))) (ec53842_526_1_8795 s (ec53842_526_1_9032 s (ec53842_526_1_7292 s (ec53842_526_1_7254 s (ec53842_526_1_8664 s (ec53842_526_1_6984 s (ec53842_526_1_6975 s (ec53842_526_1_6843 s (ec53842_526_1_7523 s genericMarker)))))) (ec53842_526_1_8590 s)))))

private theorem ec53842_526_1_9283 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1532 (ec53842_526_1_8264 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)

private theorem ec53842_526_1_9284 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (ec53842_526_1_6502 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 ec53842_526_1_1532) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)

private theorem ec53842_526_1_9310 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1593 (ec53842_526_1_8157 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1593 (ec53842_526_1_7481 s B) (ec53842_526_1_8157 s B) (ec53842_526_1_9246 s B)

private theorem ec53842_526_1_9323 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2732 (ec53842_526_1_8662 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)

private theorem ec53842_526_1_9332 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1413 (ec53842_526_1_8230 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B)

private theorem ec53842_526_1_9358 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1501 (ec53842_526_1_7985 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)

private theorem ec53842_526_1_9382 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3497 (ec53842_526_1_8933 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p)

private theorem ec53842_526_1_9384 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1303 (ec53842_526_1_8145 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)

private theorem ec53842_526_1_9392 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2594 (ec53842_526_1_8649 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)

private theorem ec53842_526_1_9399 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1339 (ec53842_526_1_7916 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B)

private theorem ec53842_526_1_9415 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1192 (ec53842_526_1_7971 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)

private theorem ec53842_526_1_9429 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1189 (ec53842_526_1_7816 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B)

private theorem ec53842_526_1_9445 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2493 (ec53842_526_1_8617 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)

private theorem ec53842_526_1_9446 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B)

private theorem ec53842_526_1_9456 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_984 (ec53842_526_1_7701 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)

private theorem ec53842_526_1_9466 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_6678 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_3417) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)

private theorem ec53842_526_1_9467 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3417 (ec53842_526_1_8925 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)

private theorem ec53842_526_1_9468 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_733 (ec53842_526_1_7423 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_733 (ec53842_526_1_7591 s B) (ec53842_526_1_7423 s) (ec53842_526_1_9446 s B)

private theorem ec53842_526_1_9478 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_625 (ec53842_526_1_7580 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)

private theorem ec53842_526_1_9482 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2414 (ec53842_526_1_8558 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)

private theorem ec53842_526_1_9484 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_421 (ec53842_526_1_7134 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B)

private theorem ec53842_526_1_9497 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_396 (ec53842_526_1_7488 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B)

private theorem ec53842_526_1_9499 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_227 (ec53842_526_1_6891 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B)

private theorem ec53842_526_1_9505 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_194 (ec53842_526_1_7087 s) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B)

private theorem ec53842_526_1_9507 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_111 ec53842_526_1_827 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8598 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B)

private theorem ec53842_526_1_9508 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2204 (ec53842_526_1_8489 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst)

private theorem ec53842_526_1_9509 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (ec53842_526_1_6794 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_2204) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst)

private theorem ec53842_526_1_9519 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800)) (ec53842_526_1_9507 s B)

private theorem ec53842_526_1_9520 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_73 ec53842_526_1_1006 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8634 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B)

private theorem ec53842_526_1_9521 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3303 (ec53842_526_1_8917 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)

private theorem ec53842_526_1_9525 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2199) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8615 s B (nat_lit 1048576) (ec53842_526_1_9519 s B)

private theorem ec53842_526_1_9526 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_2064 (ec53842_526_1_8297 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)

private theorem ec53842_526_1_9528 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 (nat_lit 1)) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400)) (ec53842_526_1_9520 s B)

private theorem ec53842_526_1_9532 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_2205) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8651 s B (nat_lit 1048576) (ec53842_526_1_9528 s B)

private theorem ec53842_526_1_9539 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1928 (ec53842_526_1_8194 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst)

private theorem ec53842_526_1_9545 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3237 (ec53842_526_1_8910 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p)

private theorem ec53842_526_1_9550 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1748 (ec53842_526_1_8102 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)

private theorem ec53842_526_1_9560 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1687 (ec53842_526_1_8025 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9561 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (ec53842_526_1_6522 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_1687) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst)

private theorem ec53842_526_1_9571 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_3126 (ec53842_526_1_8864 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p)

private theorem ec53842_526_1_9573 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1534 (ec53842_526_1_7861 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)

private theorem ec53842_526_1_9584 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1497 (ec53842_526_1_7798 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)

private theorem ec53842_526_1_9593 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1327 (ec53842_526_1_7718 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst)

private theorem ec53842_526_1_9594 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2970 (ec53842_526_1_8860 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)

private theorem ec53842_526_1_9601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_1098 (ec53842_526_1_7685 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)

private theorem ec53842_526_1_9610 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_814 (ec53842_526_1_7628 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)

private theorem ec53842_526_1_9614 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2868 (ec53842_526_1_8785 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p)

private theorem ec53842_526_1_9619 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 ec53842_526_1_588) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst)

private theorem ec53842_526_1_9620 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_588 (ec53842_526_1_7582 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst)

private theorem ec53842_526_1_9627 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_430 (ec53842_526_1_7489 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst)

private theorem ec53842_526_1_9628 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 ec53842_526_1_430) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8721 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst)

private theorem ec53842_526_1_9636 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2721 (ec53842_526_1_8775 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p)

private theorem ec53842_526_1_9638 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_305 (ec53842_526_1_7086 b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)

private theorem ec53842_526_1_9645 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) ec53842_526_1_32 ec53842_526_1_870 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8720 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)

private theorem ec53842_526_1_9651 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 (nat_lit 1)) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)

private theorem ec53842_526_1_9658 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2639 (ec53842_526_1_8712 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p)

private theorem ec53842_526_1_9660 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8718 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3187) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8723 s b inst ec53842_526_1_335 ec53842_526_1_3187 (nat_lit 1048576) (ec53842_526_1_9651 s b inst)

private theorem ec53842_526_1_9677 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2477 (ec53842_526_1_8703 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)

private theorem ec53842_526_1_9693 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2315 (ec53842_526_1_8675 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p)

private theorem ec53842_526_1_9703 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2216 (ec53842_526_1_8661 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p)

private theorem ec53842_526_1_9704 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_6544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_2216) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p)

private theorem ec53842_526_1_9713 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_2027 (ec53842_526_1_8609 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p)

private theorem ec53842_526_1_9716 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1923 (ec53842_526_1_8552 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)

private theorem ec53842_526_1_9720 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1740 (ec53842_526_1_8196 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p)

private theorem ec53842_526_1_9723 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1654 (ec53842_526_1_8128 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p)

private theorem ec53842_526_1_9727 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1592 (ec53842_526_1_7980 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p)

private theorem ec53842_526_1_9730 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1407 (ec53842_526_1_7909 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p)

private theorem ec53842_526_1_9735 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1307 (ec53842_526_1_7795 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p)

private theorem ec53842_526_1_9738 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_1169 (ec53842_526_1_7665 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p)

private theorem ec53842_526_1_9742 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_993 (ec53842_526_1_7492 s p) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p)

private theorem ec53842_526_1_9781 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (ec53842_526_1_6868 s) ec53842_526_1_4955 → @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_4069 ec53842_526_1_4955 (ec53842_526_1_8977 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p))

private theorem ec53842_526_1_9782 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_7084 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_714) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9783 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_714) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9784 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_714 (ec53842_526_1_6654 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_714 (ec53842_526_1_7084 s p) (ec53842_526_1_6654 s) (ec53842_526_1_9742 s p)

private theorem ec53842_526_1_9786 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_1696 ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst ec53842_526_1_335 ec53842_526_1_1696 ec53842_526_1_3229 ec53842_526_1_3489 (ec53842_526_1_8721 s b inst (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3333377114562068854484305640304)) (ec53842_526_1_9645 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_430 ec53842_526_1_1696 (ec53842_526_1_7489 b inst) (ec53842_526_1_9620 s b inst))

private theorem ec53842_526_1_9787 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3229 ec53842_526_1_3489) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9786 s b inst ec53842_526_1_2445

private theorem ec53842_526_1_9811 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 285768104748348472614727973933)) ec53842_526_1_4824) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_4824 Bool.false (nat_lit 285768104748348472614727973933) (ec53842_526_1_9787 s b inst)

private theorem ec53842_526_1_9818 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (ec53842_526_1_140 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_373) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9819 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_373 ec53842_526_1_3516 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9820 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_140 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_373) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_373 (ec53842_526_1_140 s) ec53842_526_1_3516 (ec53842_526_1_9784 s p)

private theorem ec53842_526_1_9822 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) ec53842_526_1_5678 → @Eq Real (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) ec53842_526_1_4046 ec53842_526_1_5678 (ec53842_526_1_9782 s p)

private theorem ec53842_526_1_9828 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5433 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_4847 ec53842_526_1_5433 Bool.false Bool.false (ec53842_526_1_9811 s b inst)

private theorem ec53842_526_1_9832 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) (Nat.add ec53842_526_1_4687 ec53842_526_1_4795) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p) ec53842_526_1_4687 ec53842_526_1_4795 (ec53842_526_1_8978 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p))

private theorem ec53842_526_1_9837 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_4779 ec53842_526_1_5841) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_4779 ec53842_526_1_5841 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4741 Bool.false (nat_lit 3276799) (ec53842_526_1_8606 s B (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2760 ec53842_526_1_3578 (ec53842_526_1_8604 s B (ec53842_526_1_6523 s) ec53842_526_1_2603 (nat_lit 30000) (ec53842_526_1_8597 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B)) (ec53842_526_1_6959 s))) (ec53842_526_1_8603 s B ec53842_526_1_4637 ec53842_526_1_5349 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_4573 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_6510 s) (ec53842_526_1_6500 s) ec53842_526_1_3463 ec53842_526_1_2339 (ec53842_526_1_8597 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_8593 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B)) (ec53842_526_1_6620 s))) (ec53842_526_1_8608 s B ec53842_526_1_5322 Bool.true (nat_lit 49) (ec53842_526_1_8602 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6650 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6502 s) ec53842_526_1_512) ec53842_526_1_3656 ec53842_526_1_4437 (ec53842_526_1_8604 s B (ec53842_526_1_6650 s) ec53842_526_1_3553 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_1964 (ec53842_526_1_6650 s) (ec53842_526_1_8555 s B) (ec53842_526_1_8595 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6502 s) ec53842_526_1_512 ec53842_526_1_3339 ec53842_526_1_2415 (ec53842_526_1_9284 s B) (ec53842_526_1_9525 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6502 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_295 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 15000))).1))))

private theorem ec53842_526_1_9844 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6687 s) (ec53842_526_1_6738 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4259 ec53842_526_1_5013) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_4259 ec53842_526_1_5013 (ec53842_526_1_8985 s p (ec53842_526_1_6523 s) ec53842_526_1_4220 (nat_lit 5000) (ec53842_526_1_8977 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p))) (ec53842_526_1_8978 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p))

private theorem ec53842_526_1_9845 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4259 ec53842_526_1_5013) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9844 s p (ec53842_526_1_6961 s)

private theorem ec53842_526_1_9846 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_2557 ec53842_526_1_5540) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_2557 ec53842_526_1_5540 Bool.true Bool.true (ec53842_526_1_8608 s B ec53842_526_1_2395 Bool.true (nat_lit 118842243771396506287236710347571129) (ec53842_526_1_8602 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2199 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8596 s B)) (ec53842_526_1_9519 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8603 s B ec53842_526_1_4072 ec53842_526_1_4782 Bool.true Bool.false (ec53842_526_1_8602 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2675 ec53842_526_1_2413 (ec53842_526_1_8604 s B ec53842_526_1_1638 ec53842_526_1_2501 (nat_lit 100) (ec53842_526_1_8597 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B))) (ec53842_526_1_8615 s B (nat_lit 70) (ec53842_526_1_9519 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53842_526_1_8608 s B ec53842_526_1_4743 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_6502 s) (ec53842_526_1_6779 s) ec53842_526_1_3293 ec53842_526_1_3101 (ec53842_526_1_8597 s B ec53842_526_1_1532 (ec53842_526_1_6502 s) (ec53842_526_1_8264 s B) (ec53842_526_1_9217 s B)) (ec53842_526_1_8593 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_6618 s))))

private theorem ec53842_526_1_9853 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_241 ec53842_526_1_1862 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9854 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_1638) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9855 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_1638 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_241) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_241 ec53842_526_1_1638 ec53842_526_1_1862 (ec53842_526_1_9819 s p)

private theorem ec53842_526_1_9856 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec53842_526_1_140 s)) (Nat.mul (nat_lit 7) ec53842_526_1_3948) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p (ec53842_526_1_140 s) ec53842_526_1_3948 (nat_lit 7) (ec53842_526_1_9818 s p)

private theorem ec53842_526_1_9861 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6062 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_5732 ec53842_526_1_6062 Bool.true Bool.true (ec53842_526_1_9846 s B)

private theorem ec53842_526_1_9885 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5668) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5668 Bool.false (nat_lit 4915199) (ec53842_526_1_9845 s p)

private theorem ec53842_526_1_9886 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4940 ec53842_526_1_5469) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_4940 ec53842_526_1_5469 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4893 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6791 s) (ec53842_526_1_6479 s) ec53842_526_1_3412 ec53842_526_1_3589 (ec53842_526_1_8637 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_9066 s B) (ec53842_526_1_6566 s).2)) (ec53842_526_1_8647 s B ec53842_526_1_4482 ec53842_526_1_4252 Bool.false Bool.false (ec53842_526_1_8641 s B ec53842_526_1_4382 Bool.false (nat_lit 6553599) (ec53842_526_1_8642 s B (ec53842_526_1_6673 s) (ec53842_526_1_6712 s) ec53842_526_1_3069 ec53842_526_1_2494 (ec53842_526_1_8645 s B (ec53842_526_1_6523 s) ec53842_526_1_2966 (nat_lit 10) (ec53842_526_1_8637 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B))) (ec53842_526_1_8638 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B)) (ec53842_526_1_6966 s))) (ec53842_526_1_8641 s B ec53842_526_1_4141 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_6837 s) (ec53842_526_1_6821 s) ec53842_526_1_2318 ec53842_526_1_2750 (ec53842_526_1_8637 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B)) (ec53842_526_1_8637 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6809 s))))

private theorem ec53842_526_1_9889 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6956 s p) (ec53842_526_1_6922 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4792 ec53842_526_1_4648) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6922 s p) (ec53842_526_1_6956 s p) ec53842_526_1_4792 ec53842_526_1_4648 (ec53842_526_1_8977 s p ec53842_526_1_2868 (ec53842_526_1_6922 s p) (ec53842_526_1_8785 s p) (ec53842_526_1_9594 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p))

private theorem ec53842_526_1_9893 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4792 ec53842_526_1_4648) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9889 s p (ec53842_526_1_7512 s p)

private theorem ec53842_526_1_9894 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4701 ec53842_526_1_4769) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_6497 s) (ec53842_526_1_6483 s) ec53842_526_1_4701 ec53842_526_1_4769 (ec53842_526_1_8977 s p ec53842_526_1_2477 (ec53842_526_1_6497 s) (ec53842_526_1_8703 s p) (ec53842_526_1_9658 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p))

private theorem ec53842_526_1_9895 :
    ∀ (s : Nat) (p : Nat.Primes), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) ec53842_526_1_161 ec53842_526_1_951 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8976 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9896 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_513 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 ec53842_526_1_161) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9897 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_513) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 ec53842_526_1_161) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p ec53842_526_1_161 ec53842_526_1_513 ec53842_526_1_951 (ec53842_526_1_9853 s p)

private theorem ec53842_526_1_9898 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec53842_526_1_1638)) (Nat.mul (nat_lit 100) ec53842_526_1_3902) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8985 s p ec53842_526_1_1638 ec53842_526_1_3902 (nat_lit 100) (ec53842_526_1_9854 s p)

private theorem ec53842_526_1_9899 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec53842_526_1_1638) (Nat.mul (nat_lit 1) ec53842_526_1_3890) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8986 s p ec53842_526_1_1638 ec53842_526_1_3890 (nat_lit 1) (ec53842_526_1_9855 s p)

private theorem ec53842_526_1_9900 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4701 ec53842_526_1_4769) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9894 s p (ec53842_526_1_6622 s)

private theorem ec53842_526_1_9921 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5427 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5686 ec53842_526_1_5427) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5686 ec53842_526_1_5427 Bool.false Bool.false (ec53842_526_1_9885 s p)

private theorem ec53842_526_1_9924 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5663) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5663 Bool.false (nat_lit 499) (ec53842_526_1_9893 s p)

private theorem ec53842_526_1_9925 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) ec53842_526_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3596 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8978 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600)) (ec53842_526_1_9895 s p)

private theorem ec53842_526_1_9926 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53842_526_1_335) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3596 (nat_lit 1)) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8977 s p (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 118842243771396506396758474870001600)) (ec53842_526_1_9895 s p)

private theorem ec53842_526_1_9927 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_3341 ec53842_526_1_5534 → @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_3821 ec53842_526_1_5534 (ec53842_526_1_9897 s p)

private theorem ec53842_526_1_9928 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5665) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5665 Bool.false (nat_lit 499) (ec53842_526_1_9900 s p)

private theorem ec53842_526_1_9929 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) ec53842_526_1_569 ec53842_526_1_3839 → @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_3984 ec53842_526_1_3839 (ec53842_526_1_9898 s p)

private theorem ec53842_526_1_9957 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5174 ec53842_526_1_5289) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_5174 ec53842_526_1_5289 Bool.true Bool.false (ec53842_526_1_8641 s B ec53842_526_1_5139 Bool.true (nat_lit 65535999) (ec53842_526_1_8639 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3174 ec53842_526_1_4283 (ec53842_526_1_8645 s B (ec53842_526_1_6726 s) ec53842_526_1_3115 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_3034 ec53842_526_1_2303 (ec53842_526_1_8638 s B ec53842_526_1_1189 (ec53842_526_1_6523 s) (ec53842_526_1_7816 s) (ec53842_526_1_9399 s B)) (ec53842_526_1_9532 s B)) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_8641 s B ec53842_526_1_5258 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_7287 s B) (ec53842_526_1_7385 s B) ec53842_526_1_3486 ec53842_526_1_4385 (ec53842_526_1_8637 s B ec53842_526_1_1807 (ec53842_526_1_7287 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B)) (ec53842_526_1_8644 s B (ec53842_526_1_6930 s B) (ec53842_526_1_6837 s) ec53842_526_1_3224 ec53842_526_1_2351 (ec53842_526_1_8638 s B ec53842_526_1_1501 (ec53842_526_1_6930 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_8638 s B ec53842_526_1_73 (ec53842_526_1_6837 s) ec53842_526_1_1006 (ec53842_526_1_9505 s B))) (ec53842_526_1_8112 s B hB)))

private theorem ec53842_526_1_9964 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6868 s) (ec53842_526_1_6753 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9781 s p (ec53842_526_1_8978 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p))

private theorem ec53842_526_1_9970 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6139 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5685 ec53842_526_1_6139) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5685 ec53842_526_1_6139 Bool.false Bool.false (ec53842_526_1_9924 s p)

private theorem ec53842_526_1_9971 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real ec53842_526_1_513 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3826) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_3826 (ec53842_526_1_8988 s p) (ec53842_526_1_9896 s p)

private theorem ec53842_526_1_9972 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3826) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9971 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec53842_526_1_9973 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53842_526_1_335) (Nat.mul (nat_lit 70) ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9007 s p (nat_lit 70) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_9974 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_335) (Nat.mul (nat_lit 1048576) ec53842_526_1_3735) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9007 s p (nat_lit 1048576) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_9975 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53842_526_1_335)) (Nat.mul (nat_lit 18446744073709551616) ec53842_526_1_3777) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8985 s p ec53842_526_1_335 ec53842_526_1_3777 (nat_lit 18446744073709551616) (ec53842_526_1_9926 s p)

private theorem ec53842_526_1_9977 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5722 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5681 ec53842_526_1_5722) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5681 ec53842_526_1_5722 Bool.false Bool.false (ec53842_526_1_9928 s p)

private theorem ec53842_526_1_9980 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5307 ec53842_526_1_5057) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8603 s B ec53842_526_1_5307 ec53842_526_1_5057 Bool.false Bool.true (ec53842_526_1_8608 s B ec53842_526_1_5285 Bool.false (nat_lit 99) (ec53842_526_1_8606 s B (ec53842_526_1_7070 s B) (ec53842_526_1_6930 s B) ec53842_526_1_4694 ec53842_526_1_2988 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8596 s B) (ec53842_526_1_6779 s) (ec53842_526_1_6445 B) ec53842_526_1_3107 ec53842_526_1_3223 (ec53842_526_1_8597 s B ec53842_526_1_1303 (ec53842_526_1_6779 s) (ec53842_526_1_8145 s B) (ec53842_526_1_9332 s B)) (ec53842_526_1_8597 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_8593 s B ec53842_526_1_1192 (ec53842_526_1_6930 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_7669 s B hB))) (ec53842_526_1_8608 s B ec53842_526_1_5016 Bool.true (nat_lit 98303999999) (ec53842_526_1_8602 s B (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2973 ec53842_526_1_4111 (ec53842_526_1_8604 s B (ec53842_526_1_6726 s) ec53842_526_1_2864 (nat_lit 65536) (ec53842_526_1_8597 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B))) (ec53842_526_1_8607 s B (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2658 ec53842_526_1_2415 (ec53842_526_1_8593 s B ec53842_526_1_421 (ec53842_526_1_6523 s) (ec53842_526_1_7134 s) (ec53842_526_1_9468 s B)) (ec53842_526_1_9525 s B)) (ec53842_526_1_7727 s genericMarker)))

private theorem ec53842_526_1_9989 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4069 ec53842_526_1_4955) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9964 s p (ec53842_526_1_8680 s)

private theorem ec53842_526_1_10003 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3735 (ec53842_526_1_8988 s p) (ec53842_526_1_9925 s p)

private theorem ec53842_526_1_10004 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add (nat_lit 0) ec53842_526_1_3735) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10003 s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec53842_526_1_10005 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_3905) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_3905 Bool.false (nat_lit 4915199) (ec53842_526_1_9972 s p)

private theorem ec53842_526_1_10006 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (ec53842_526_1_6726 s) ec53842_526_1_4274 → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_3867 ec53842_526_1_4274 (ec53842_526_1_9975 s p)

private theorem ec53842_526_1_10008 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_7018 s) (ec53842_526_1_6856 s) ec53842_526_1_4197 ec53842_526_1_5091 (ec53842_526_1_8722 s b inst (ec53842_526_1_6866 s) ec53842_526_1_4170 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6647 s) ec53842_526_1_512 ec53842_526_1_4112 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst)) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4197 ec53842_526_1_5091) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10008 s b inst (ec53842_526_1_6957 s (ec53842_526_1_6831 s (ec53842_526_1_1420 (ec53842_526_1_6647 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 1) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker)))))

private theorem ec53842_526_1_10027 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5627) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5627 Bool.false (nat_lit 4915199) (ec53842_526_1_9989 s p)

private theorem ec53842_526_1_10039 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 544258255740731391)) ec53842_526_1_5692) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5692 Bool.true (nat_lit 544258255740731391) (ec53842_526_1_10020 s genericMarker b inst)

private theorem ec53842_526_1_10045 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 29710560942849126571809177517916159)) ec53842_526_1_3861) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_3861 Bool.true (nat_lit 29710560942849126571809177517916159) (ec53842_526_1_10004 s p)

private theorem ec53842_526_1_10086 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6155 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5643 ec53842_526_1_6155) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5643 ec53842_526_1_6155 Bool.false Bool.true (ec53842_526_1_10027 s p)

private theorem ec53842_526_1_10089 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6789 s) (ec53842_526_1_6659 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4898 ec53842_526_1_4147) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6659 s) (ec53842_526_1_6789 s) ec53842_526_1_4898 ec53842_526_1_4147 (ec53842_526_1_8977 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p))

private theorem ec53842_526_1_10091 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4898 ec53842_526_1_4147) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10089 s p (ec53842_526_1_7222 s)

private theorem ec53842_526_1_10096 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @LT.lt Real Real.instLT (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8733 s b inst (ec53842_526_1_6817 s) (ec53842_526_1_6700 s) ec53842_526_1_4161 ec53842_526_1_5078 (ec53842_526_1_8722 s b inst (ec53842_526_1_6647 s) ec53842_526_1_4091 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_1748 (ec53842_526_1_6647 s) (ec53842_526_1_8102 s b inst) (ec53842_526_1_9539 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6522 s) ec53842_526_1_512 ec53842_526_1_4057 ec53842_526_1_3334 (ec53842_526_1_9561 s b inst) (ec53842_526_1_9660 s b inst))

private theorem ec53842_526_1_10100 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4161 ec53842_526_1_5078) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10096 s b inst (ec53842_526_1_6758 s (ec53842_526_1_6709 s (ec53842_526_1_1420 (ec53842_526_1_6522 s) ec53842_526_1_6332 (ec53842_526_1_1396 (nat_lit 2) (ec53842_526_1_6522 s) (ec53842_526_1_7329 s genericMarker)))))

private theorem ec53842_526_1_10105 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_4008 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3941 ec53842_526_1_4008) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_3941 ec53842_526_1_4008 Bool.true Bool.false (ec53842_526_1_10045 s p)

private theorem ec53842_526_1_10116 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 8304721919871)) ec53842_526_1_5666) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5666 Bool.true (nat_lit 8304721919871) (ec53842_526_1_10100 s genericMarker b inst)

private theorem ec53842_526_1_10118 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5611) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5611 Bool.false (nat_lit 499) (ec53842_526_1_10091 s p)

private theorem ec53842_526_1_10131 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5704 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5684 ec53842_526_1_5704 Bool.true Bool.true (ec53842_526_1_10116 s genericMarker b inst)

private theorem ec53842_526_1_10136 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4564 ec53842_526_1_4733) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7353 s p) (ec53842_526_1_7359 s p) ec53842_526_1_4564 ec53842_526_1_4733 (ec53842_526_1_8977 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p)) (ec53842_526_1_8977 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p))

private theorem ec53842_526_1_10138 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4564 ec53842_526_1_4733) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10136 s p (ec53842_526_1_7324 s p)

private theorem ec53842_526_1_10140 :
    ∀ (s : Nat) (p : Nat.Primes), @LE.le Real Real.instLE (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4126 ec53842_526_1_4850) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8979 s p) (ec53842_526_1_6789 s) (ec53842_526_1_6932 s) ec53842_526_1_4126 ec53842_526_1_4850 (ec53842_526_1_8977 s p ec53842_526_1_1169 (ec53842_526_1_6789 s) (ec53842_526_1_7665 s p) (ec53842_526_1_9735 s p)) (ec53842_526_1_8978 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p))

private theorem ec53842_526_1_10144 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5792 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5629 ec53842_526_1_5792) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5629 ec53842_526_1_5792 Bool.false Bool.false (ec53842_526_1_10118 s p)

private theorem ec53842_526_1_10153 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5628) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5628 Bool.false (nat_lit 499) (ec53842_526_1_10138 s p)

private theorem ec53842_526_1_10163 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7346 s p) (ec53842_526_1_7430 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5699 ec53842_526_1_4841) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_7430 s p) (ec53842_526_1_7346 s p) ec53842_526_1_5699 ec53842_526_1_4841 (ec53842_526_1_8983 s p (ec53842_526_1_6956 s p) (ec53842_526_1_6932 s) ec53842_526_1_4658 ec53842_526_1_4855 (ec53842_526_1_8977 s p ec53842_526_1_2315 (ec53842_526_1_6956 s p) (ec53842_526_1_8675 s p) (ec53842_526_1_9677 s p)) (ec53842_526_1_8977 s p ec53842_526_1_3237 (ec53842_526_1_6932 s) (ec53842_526_1_8910 s p) (ec53842_526_1_9521 s p))) (ec53842_526_1_8978 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p))

private theorem ec53842_526_1_10170 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5372 ec53842_526_1_6066) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5372 ec53842_526_1_6066 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5358 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_7090 s b inst) (ec53842_526_1_7170 s b inst) ec53842_526_1_3977 ec53842_526_1_4313 (ec53842_526_1_8721 s b inst ec53842_526_1_1534 (ec53842_526_1_7090 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2414 (ec53842_526_1_7170 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6981 s b inst) (ec53842_526_1_7053 s b inst) (ec53842_526_1_6938 s b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5489 ec53842_526_1_5563 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5470 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6707 s) (ec53842_526_1_6794 s) ec53842_526_1_4449 ec53842_526_1_4285 (ec53842_526_1_8721 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_9509 s b inst) (ec53842_526_1_7256 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5530 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6469 s) (ec53842_526_1_6707 s) ec53842_526_1_4520 ec53842_526_1_4444 (ec53842_526_1_8721 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2594 (ec53842_526_1_6707 s) (ec53842_526_1_8649 s b inst) (ec53842_526_1_9323 s b inst)) (ec53842_526_1_6621 s))))

private theorem ec53842_526_1_10176 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4126 ec53842_526_1_4850) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10140 s p (ec53842_526_1_7854 s (ec53842_526_1_656 (ec53842_526_1_7220 s) (Nat.add ec53842_526_1_2657 ec53842_526_1_829) (ec53842_526_1_6607 s) (ec53842_526_1_6747 s) ec53842_526_1_1202 ec53842_526_1_877 (ec53842_526_1_7898 s) (ec53842_526_1_8174 s) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec53842_526_1_7361 s ec53842_526_1_2657 ec53842_526_1_829 Bool.false Bool.false (ec53842_526_1_8964 s) (ec53842_526_1_7354 s ec53842_526_1_669 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_689 (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_7277 s) ec53842_526_1_563 ec53842_526_1_689 (ec53842_526_1_8362 s)) (ec53842_526_1_7339 s) ec53842_526_1_6295))))

private theorem ec53842_526_1_10179 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6195 ec53842_526_1_6189 Bool.false Bool.false (ec53842_526_1_10170 s b inst)

private theorem ec53842_526_1_10180 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_323 ec53842_526_1_175) ec53842_526_1_183 ec53842_526_1_5090 ec53842_526_1_3534 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8718 s b inst) ec53842_526_1_323 ec53842_526_1_175 ec53842_526_1_3748 ec53842_526_1_3734 (ec53842_526_1_8722 s b inst ec53842_526_1_174 ec53842_526_1_3604 (nat_lit 3) (ec53842_526_1_8721 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst))) (ec53842_526_1_8721 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst))) (ec53842_526_1_9619 s b inst)

private theorem ec53842_526_1_10181 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5090 ec53842_526_1_3534) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10180 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 200) (nat_lit 3) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

private theorem ec53842_526_1_10189 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5602) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5602 Bool.false (nat_lit 499) (ec53842_526_1_10176 s p)

private theorem ec53842_526_1_10190 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 37401142543751129340168896383)) ec53842_526_1_5591) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5591 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_10181 s b inst)

private theorem ec53842_526_1_10192 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6678 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4924 ec53842_526_1_3817) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6678 s) ec53842_526_1_512 ec53842_526_1_4924 ec53842_526_1_3817 (ec53842_526_1_9466 s p) (ec53842_526_1_9974 s p)

private theorem ec53842_526_1_10201 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5023 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5605 ec53842_526_1_5023 Bool.false Bool.false (ec53842_526_1_10190 s b inst)

private theorem ec53842_526_1_10213 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5254 ec53842_526_1_6068) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5254 ec53842_526_1_6068 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5216 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_6806 b inst) (ec53842_526_1_6874 b inst) ec53842_526_1_4406 ec53842_526_1_3337 (ec53842_526_1_8721 s b inst ec53842_526_1_2493 (ec53842_526_1_6806 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6646 b inst) (ec53842_526_1_6614 b inst)))) (ec53842_526_1_8724 s b inst ec53842_526_1_5585 ec53842_526_1_5488 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5570 Bool.false (nat_lit 12671) (ec53842_526_1_8725 s b inst (ec53842_526_1_6480 s) (ec53842_526_1_6469 s) ec53842_526_1_4575 ec53842_526_1_4487 (ec53842_526_1_8721 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_2732 (ec53842_526_1_6469 s) (ec53842_526_1_8662 s b inst) (ec53842_526_1_9227 s b inst)) (ec53842_526_1_6437 s))) (ec53842_526_1_8726 s b inst ec53842_526_1_5460 Bool.false (nat_lit 830472191) (ec53842_526_1_8725 s b inst (ec53842_526_1_6657 s) (ec53842_526_1_6675 s) ec53842_526_1_4107 ec53842_526_1_4613 (ec53842_526_1_8722 s b inst (ec53842_526_1_6522 s) ec53842_526_1_4016 (nat_lit 10000) (ec53842_526_1_8721 s b inst ec53842_526_1_1687 (ec53842_526_1_6522 s) (ec53842_526_1_8025 s b inst) (ec53842_526_1_9550 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst)) (ec53842_526_1_6965 s))))

private theorem ec53842_526_1_10221 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5208 ec53842_526_1_4901) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5208 ec53842_526_1_4901 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_5165 Bool.true (nat_lit 99) (ec53842_526_1_8639 s B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec53842_526_1_6712 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6479 s) ec53842_526_1_512) ec53842_526_1_2634 ec53842_526_1_4596 (ec53842_526_1_8645 s B (ec53842_526_1_6712 s) ec53842_526_1_2462 (nat_lit 65536) (ec53842_526_1_8637 s B ec53842_526_1_194 (ec53842_526_1_6712 s) (ec53842_526_1_7087 s) (ec53842_526_1_9497 s B))) (ec53842_526_1_8644 s B (ec53842_526_1_6479 s) ec53842_526_1_512 ec53842_526_1_3589 ec53842_526_1_2303 (ec53842_526_1_9066 s B) (ec53842_526_1_9532 s B)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec53842_526_1_6479 s)).2.1 (ec53842_526_1_6435 s ec53842_526_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1))) (ec53842_526_1_8647 s B ec53842_526_1_2574 ec53842_526_1_4138 Bool.true Bool.true (ec53842_526_1_8641 s B ec53842_526_1_2326 Bool.true (nat_lit 79228162514264337524824368742329) (ec53842_526_1_8639 s B OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_2205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8633 s B)) (ec53842_526_1_9528 s B) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8639 s B ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2754 ec53842_526_1_2364 (ec53842_526_1_8645 s B ec53842_526_1_1638 ec53842_526_1_2679 (nat_lit 100) (ec53842_526_1_8637 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B))) (ec53842_526_1_8651 s B (nat_lit 70) (ec53842_526_1_9528 s B)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))

private theorem ec53842_526_1_10227 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_5949 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_5856 ec53842_526_1_5949 Bool.true Bool.false (ec53842_526_1_10221 s B)

private theorem ec53842_526_1_10232 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5127 ec53842_526_1_3433) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5127 ec53842_526_1_3433 Bool.false Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5101 Bool.false (nat_lit 127) (ec53842_526_1_8730 s b inst (ec53842_526_1_6691 b inst) (ec53842_526_1_6522 s) ec53842_526_1_3418 ec53842_526_1_4057 (ec53842_526_1_8721 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9561 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec53842_526_1_6519 b inst) (ec53842_526_1_140 s) (ec53842_526_1_6656 s b inst hb) (ec53842_526_1_7604 b inst inst_1)))) (ec53842_526_1_8726 s b inst ec53842_526_1_3308 Bool.true (nat_lit 285767534043495568916428618797) (ec53842_526_1_8733 s b inst OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_3187 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_8718 s b inst)) (ec53842_526_1_9651 s b inst) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec53842_526_1_10238 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6142 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5594 ec53842_526_1_6142 Bool.true Bool.true (ec53842_526_1_10232 s b inst inst_1 hb)

private theorem ec53842_526_1_10244 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) (Nat.add ec53842_526_1_4497 ec53842_526_1_4550) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p) ec53842_526_1_4497 ec53842_526_1_4550 (ec53842_526_1_8978 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2027 (ec53842_526_1_7353 s p) (ec53842_526_1_8609 s p) (ec53842_526_1_9703 s p))

private theorem ec53842_526_1_10245 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), @Eq Real (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8729 s b inst (ec53842_526_1_6874 b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6691 b inst) ec53842_526_1_183) ec53842_526_1_3336 ec53842_526_1_4897 (ec53842_526_1_8721 s b inst ec53842_526_1_32 (ec53842_526_1_6874 b inst) ec53842_526_1_870 (ec53842_526_1_9638 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_6691 b inst) ec53842_526_1_183 ec53842_526_1_3424 ec53842_526_1_3534 (ec53842_526_1_8716 s b inst ec53842_526_1_305 (ec53842_526_1_6691 b inst) (ec53842_526_1_7086 b inst) (ec53842_526_1_9627 s b inst)) (ec53842_526_1_9619 s b inst))

private theorem ec53842_526_1_10247 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_3336 ec53842_526_1_4897) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_10245 s b inst ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec53842_526_1_6646 b inst) (ec53842_526_1_6519 b inst) Bool.false (nat_lit 200) (nat_lit 1) (ec53842_526_1_7075 b inst) (@Eq.refl Bool Bool.true)).1 (ec53842_526_1_7604 b inst inst_1))

private theorem ec53842_526_1_10252 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ (nat_lit 127)) ec53842_526_1_5441) Bool.false :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8726 s b inst ec53842_526_1_5441 Bool.false (nat_lit 127) (ec53842_526_1_10247 s b inst inst_1)

private theorem ec53842_526_1_10256 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6753 s) (ec53842_526_1_6795 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5772 ec53842_526_1_4101) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_5772 ec53842_526_1_4101 (ec53842_526_1_8983 s p ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_4812 ec53842_526_1_4991 (ec53842_526_1_8977 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)) (ec53842_526_1_8977 s p ec53842_526_1_3548 (ec53842_526_1_6687 s) (ec53842_526_1_8959 s p) (ec53842_526_1_8973 s p))) (ec53842_526_1_8978 s p ec53842_526_1_993 (ec53842_526_1_6753 s) (ec53842_526_1_7492 s p) (ec53842_526_1_9738 s p))

private theorem ec53842_526_1_10257 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec53842_526_1_1804 ec53842_526_1_1796) (Nat.add ec53842_526_1_4823 ec53842_526_1_3968) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_4823 ec53842_526_1_3968 (ec53842_526_1_8978 s p ec53842_526_1_2970 ec53842_526_1_1804 (ec53842_526_1_8860 s p) (ec53842_526_1_9571 s p)) (ec53842_526_1_9899 s p)

private theorem ec53842_526_1_10258 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5772 ec53842_526_1_4101) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10256 s p (ec53842_526_1_7881 s genericMarker)

private theorem ec53842_526_1_10261 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Nonempty b → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_5347 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5478 ec53842_526_1_5347) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5478 ec53842_526_1_5347 Bool.false Bool.true (ec53842_526_1_10252 s b inst inst_1)

private theorem ec53842_526_1_10268 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6593 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6544 s)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4626 ec53842_526_1_4392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec53842_526_1_6544 s)) (ec53842_526_1_6593 s) ec53842_526_1_4626 ec53842_526_1_4392 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec53842_526_1_8979 s p) (ec53842_526_1_6544 s) ec53842_526_1_4626 (ec53842_526_1_9704 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p))

private theorem ec53842_526_1_10269 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4626 ec53842_526_1_4392) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10268 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec53842_526_1_6544 s))

private theorem ec53842_526_1_10272 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5985) Bool.false :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5985 Bool.false (nat_lit 4915199) (ec53842_526_1_10258 s genericMarker p)

private theorem ec53842_526_1_10273 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8011 s) (Nat.add ec53842_526_1_5998 ec53842_526_1_6182) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_8022 s ec53842_526_1_5998 ec53842_526_1_6182 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_3862 ec53842_526_1_5819 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_2154 ec53842_526_1_2262 Bool.true Bool.false (ec53842_526_1_8021 s ec53842_526_1_1931 Bool.true (nat_lit 287119882158474428743679999929) (ec53842_526_1_8023 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1782 (ec53842_526_1_8024 s) (ec53842_526_1_9237 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_8021 s ec53842_526_1_2040 Bool.false (nat_lit 49) (ec53842_526_1_8026 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_513 (nat_lit 0) ec53842_526_1_1979 (ec53842_526_1_8024 s) (ec53842_526_1_8008 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec53842_526_1_8022 s ec53842_526_1_3611 ec53842_526_1_5551 Bool.true Bool.false (ec53842_526_1_8023 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_2233 ec53842_526_1_1947 (ec53842_526_1_8019 s ec53842_526_1_1638 ec53842_526_1_2058 (nat_lit 100) (ec53842_526_1_8007 s ec53842_526_1_287 ec53842_526_1_1638 ec53842_526_1_1840 (ec53842_526_1_9180 s))) (ec53842_526_1_8046 s (nat_lit 70) (ec53842_526_1_9237 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec53842_526_1_8022 s ec53842_526_1_4470 ec53842_526_1_4536 Bool.false Bool.false (ec53842_526_1_8021 s ec53842_526_1_4401 Bool.false (nat_lit 49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_8011 s) (ec53842_526_1_6694 s) (ec53842_526_1_6722 s) ec53842_526_1_2680 ec53842_526_1_2947 (ec53842_526_1_8007 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)) (ec53842_526_1_8018 s (ec53842_526_1_6523 s) ec53842_526_1_2822 (nat_lit 250) (ec53842_526_1_8965 s)) (ec53842_526_1_6963 s))) (ec53842_526_1_8021 s ec53842_526_1_4435 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6738 s) (ec53842_526_1_6687 s) ec53842_526_1_2962 ec53842_526_1_2773 (ec53842_526_1_8019 s (ec53842_526_1_6523 s) ec53842_526_1_2827 (nat_lit 5000) (ec53842_526_1_8007 s ec53842_526_1_1400 (ec53842_526_1_6523 s) (ec53842_526_1_7781 s) (ec53842_526_1_8737 s))) (ec53842_526_1_8008 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s)) (ec53842_526_1_6961 s)))))) (ec53842_526_1_8022 s ec53842_526_1_5656 ec53842_526_1_5959 Bool.true Bool.true (ec53842_526_1_8022 s ec53842_526_1_4120 ec53842_526_1_5059 Bool.false Bool.true (ec53842_526_1_8021 s ec53842_526_1_4014 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6753 s) (ec53842_526_1_6868 s) ec53842_526_1_2537 ec53842_526_1_2311 (ec53842_526_1_8007 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)) (ec53842_526_1_8008 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)) (ec53842_526_1_8680 s))) (ec53842_526_1_8021 s ec53842_526_1_5003 Bool.true (nat_lit 237499) (ec53842_526_1_8023 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_3138 ec53842_526_1_4054 (ec53842_526_1_8019 s (ec53842_526_1_6726 s) ec53842_526_1_2959 (nat_lit 65536) (ec53842_526_1_8007 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s))) (ec53842_526_1_8016 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_2822 ec53842_526_1_1878 (ec53842_526_1_8965 s) (ec53842_526_1_8046 s (nat_lit 1048576) (ec53842_526_1_9237 s))) (ec53842_526_1_7805 s genericMarker)))) (ec53842_526_1_8022 s ec53842_526_1_4904 ec53842_526_1_5516 Bool.false Bool.true (ec53842_526_1_8021 s ec53842_526_1_4860 Bool.false (nat_lit 49) (ec53842_526_1_8026 s (ec53842_526_1_6795 s) (ec53842_526_1_6753 s) ec53842_526_1_4077 ec53842_526_1_2483 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec53842_526_1_8011 s) ec53842_526_1_1804 (ec53842_526_1_6687 s) ec53842_526_1_2217 ec53842_526_1_2710 (ec53842_526_1_8007 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)) (ec53842_526_1_8007 s ec53842_526_1_1256 (ec53842_526_1_6687 s) (ec53842_526_1_7666 s) (ec53842_526_1_8966 s))) (ec53842_526_1_8008 s ec53842_526_1_923 (ec53842_526_1_6753 s) (ec53842_526_1_7106 s) (ec53842_526_1_9115 s)) (ec53842_526_1_7881 s genericMarker))) (ec53842_526_1_8022 s ec53842_526_1_4679 ec53842_526_1_4188 Bool.true Bool.true (ec53842_526_1_8021 s ec53842_526_1_4612 Bool.true (nat_lit 49) (ec53842_526_1_8023 s ec53842_526_1_513 ec53842_526_1_3341 ec53842_526_1_1930 ec53842_526_1_3866 (ec53842_526_1_8007 s ec53842_526_1_125 ec53842_526_1_513 ec53842_526_1_879 (ec53842_526_1_9191 s)) (ec53842_526_1_8016 s ec53842_526_1_1804 ec53842_526_1_1796 ec53842_526_1_2218 ec53842_526_1_2236 (ec53842_526_1_8008 s ec53842_526_1_419 ec53842_526_1_1804 ec53842_526_1_3533 (ec53842_526_1_9159 s)) (ec53842_526_1_9213 s)) ec53842_526_1_6360)) (ec53842_526_1_8021 s ec53842_526_1_4103 Bool.true (nat_lit 15564799999) (ec53842_526_1_8023 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1886 ec53842_526_1_2981 (ec53842_526_1_8019 s ec53842_526_1_335 ec53842_526_1_1785 (nat_lit 18446744073709551616) (ec53842_526_1_8007 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1148479528633897716033127401600)) (ec53842_526_1_9211 s))) (ec53842_526_1_8008 s ec53842_526_1_1561 (ec53842_526_1_6726 s) (ec53842_526_1_7893 s) (ec53842_526_1_8014 s)) (ec53842_526_1_9261 s genericMarker))))))

private theorem ec53842_526_1_10283 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_4472 ec53842_526_1_5937) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_4472 ec53842_526_1_5937 Bool.false Bool.true (ec53842_526_1_8641 s B ec53842_526_1_4391 Bool.false (nat_lit 99) (ec53842_526_1_8642 s B (ec53842_526_1_6496 s) (ec53842_526_1_6775 s) ec53842_526_1_2830 ec53842_526_1_2703 (ec53842_526_1_8637 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_8638 s B ec53842_526_1_625 (ec53842_526_1_6775 s) (ec53842_526_1_7580 s) (ec53842_526_1_9456 s B)) (ec53842_526_1_6619 s))) (ec53842_526_1_9957 s genericMarker B hB)

private theorem ec53842_526_1_10284 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4993 ec53842_526_1_5565) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_7021 s) (ec53842_526_1_6896 s) ec53842_526_1_4993 ec53842_526_1_5565 (ec53842_526_1_8985 s p (ec53842_526_1_6868 s) ec53842_526_1_4977 (nat_lit 65536) (ec53842_526_1_8977 s p ec53842_526_1_3497 (ec53842_526_1_6868 s) (ec53842_526_1_8933 s p) (ec53842_526_1_9232 s p))) (ec53842_526_1_10192 s p)

private theorem ec53842_526_1_10286 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5548) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5548 Bool.false (nat_lit 499) (ec53842_526_1_10269 s p)

private theorem ec53842_526_1_10287 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4993 ec53842_526_1_5565) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10284 s p (ec53842_526_1_7554 s)

private theorem ec53842_526_1_10292 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6221 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5995 ec53842_526_1_6221) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5995 ec53842_526_1_6221 Bool.false Bool.true (ec53842_526_1_10272 s genericMarker p)

private theorem ec53842_526_1_10296 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6085 ec53842_526_1_6120) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_8647 s B ec53842_526_1_6085 ec53842_526_1_6120 Bool.true Bool.true (ec53842_526_1_10283 s genericMarker B hB)

private theorem ec53842_526_1_10301 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_4847 ec53842_526_1_5433) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_9828 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_5399 Bool.false (nat_lit 127) (ec53842_526_1_8725 s b inst (ec53842_526_1_6949 s) (ec53842_526_1_6931 s) ec53842_526_1_4346 ec53842_526_1_4193 (ec53842_526_1_8722 s b inst (ec53842_526_1_6794 s) ec53842_526_1_4280 (nat_lit 100) (ec53842_526_1_8721 s b inst ec53842_526_1_2204 (ec53842_526_1_6794 s) (ec53842_526_1_8489 s b inst) (ec53842_526_1_9482 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_7137 s)))

private theorem ec53842_526_1_10303 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5642 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5573 ec53842_526_1_5642) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5573 ec53842_526_1_5642 Bool.false Bool.false (ec53842_526_1_10286 s p)

private theorem ec53842_526_1_10304 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 74)) ec53842_526_1_5987) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5987 Bool.true (nat_lit 74) (ec53842_526_1_10287 s p)

private theorem ec53842_526_1_10310 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4785 ec53842_526_1_4051) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6643 s) (ec53842_526_1_6503 s) ec53842_526_1_4785 ec53842_526_1_4051 (ec53842_526_1_8985 s p (ec53842_526_1_6483 s) ec53842_526_1_4760 (nat_lit 10) (ec53842_526_1_8977 s p ec53842_526_1_2721 (ec53842_526_1_6483 s) (ec53842_526_1_8775 s p) (ec53842_526_1_9614 s p))) (ec53842_526_1_9856 s p)

private theorem ec53842_526_1_10315 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4785 ec53842_526_1_4051) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10310 s p (ec53842_526_1_8171 s (ec53842_526_1_7479 s genericMarker) ec53842_526_1_6331)

private theorem ec53842_526_1_10316 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5934 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5996 ec53842_526_1_5934) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5996 ec53842_526_1_5934 Bool.true Bool.false (ec53842_526_1_10304 s p)

private theorem ec53842_526_1_10323 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 49)) ec53842_526_1_5537) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5537 Bool.true (nat_lit 49) (ec53842_526_1_10315 s genericMarker p)

private theorem ec53842_526_1_10327 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6826 s) (ec53842_526_1_7627 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4344 ec53842_526_1_4427) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6826 s) (ec53842_526_1_7627 s p) ec53842_526_1_4344 ec53842_526_1_4427 (ec53842_526_1_8977 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p))

private theorem ec53842_526_1_10332 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5728 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5564 ec53842_526_1_5728) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5564 ec53842_526_1_5728 Bool.true Bool.true (ec53842_526_1_10323 s genericMarker p)

private theorem ec53842_526_1_10340 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_6826 s) (ec53842_526_1_6593 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4368 ec53842_526_1_4335) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8981 s p (ec53842_526_1_6593 s) (ec53842_526_1_6826 s) ec53842_526_1_4368 ec53842_526_1_4335 (ec53842_526_1_8977 s p ec53842_526_1_1654 (ec53842_526_1_6593 s) (ec53842_526_1_8128 s p) (ec53842_526_1_9720 s p)) (ec53842_526_1_8978 s p ec53842_526_1_1592 (ec53842_526_1_6826 s) (ec53842_526_1_7980 s p) (ec53842_526_1_9723 s p))

private theorem ec53842_526_1_10341 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4368 ec53842_526_1_4335) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10340 s p (ec53842_526_1_6692 s).2

private theorem ec53842_526_1_10352 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5471) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5471 Bool.false (nat_lit 499) (ec53842_526_1_10341 s p)

private theorem ec53842_526_1_10353 :
    ∀ (s : Nat) (p : Nat.Primes) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (Nat.add (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Nat.mul (Nat.succ n) (Nat.add (ec53842_526_1_3687 ec53842_526_1_373) ec53842_526_1_4626)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (ec53842_526_1_6544 s) (ec53842_526_1_140 s) ec53842_526_1_4626 (ec53842_526_1_3687 ec53842_526_1_373) (ec53842_526_1_9704 s p) (ec53842_526_1_9820 s p)

private theorem ec53842_526_1_10354 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (Nat.add (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Nat.mul (Nat.succ (nat_lit 349)) (Nat.add (ec53842_526_1_3687 ec53842_526_1_373) ec53842_526_1_4626)))) Bool.true → ∀ (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10353 s p (nat_lit 349)

private theorem ec53842_526_1_10355 :
    ∀ (s : Nat) (p : Nat.Primes) (s_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) s_1 → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10354 s p (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10356 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 118842243771396506396758474870001600) ec53842_526_1_3596 (ec53842_526_1_8969 s p)) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) Bool.true → @LE.le Real Real.instLE (ec53842_526_1_6544 s) (ec53842_526_1_140 s) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10355 s p Bool.true

private theorem ec53842_526_1_10366 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6819 s) (ec53842_526_1_6868 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1148479528633897716033127401600) ec53842_526_1_1616 (ec53842_526_1_7965 s) (Nat.add ec53842_526_1_5998 ec53842_526_1_6182) (ec53842_526_1_6819 s) (ec53842_526_1_6868 s) (Nat.add ec53842_526_1_2628 ec53842_526_1_2236) (ec53842_526_1_1707 ec53842_526_1_729) (ec53842_526_1_8016 s (ec53842_526_1_6694 s) ec53842_526_1_1796 ec53842_526_1_2628 ec53842_526_1_2236 (ec53842_526_1_8008 s ec53842_526_1_1142 (ec53842_526_1_6694 s) (ec53842_526_1_7505 s) (ec53842_526_1_9057 s)) (ec53842_526_1_9213 s)) (ec53842_526_1_8007 s ec53842_526_1_729 (ec53842_526_1_6868 s) ec53842_526_1_4591 (ec53842_526_1_9135 s)) (nat_lit 49) (@Eq.refl Bool Bool.true) (ec53842_526_1_10273 s genericMarker)

private theorem ec53842_526_1_10371 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6093 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5490 ec53842_526_1_6093) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5490 ec53842_526_1_6093 Bool.false Bool.false (ec53842_526_1_10352 s p)

private theorem ec53842_526_1_10376 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5629 ec53842_526_1_5792) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10144 s p (ec53842_526_1_8993 s p ec53842_526_1_5779 Bool.false (nat_lit 499) (ec53842_526_1_8981 s p (ec53842_526_1_6678 s) (ec53842_526_1_6659 s) ec53842_526_1_4923 ec53842_526_1_4900 (ec53842_526_1_8977 s p ec53842_526_1_3417 (ec53842_526_1_6678 s) (ec53842_526_1_8925 s p) (ec53842_526_1_9382 s p)) (ec53842_526_1_8978 s p ec53842_526_1_3303 (ec53842_526_1_6659 s) (ec53842_526_1_8917 s p) (ec53842_526_1_9467 s p)) (ec53842_526_1_6625 s)))

private theorem ec53842_526_1_10378 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6678 s) (ec53842_526_1_6676 s) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6678 s) (ec53842_526_1_6676 s)) (ec53842_526_1_6868 s) (ec53842_526_1_6819 s) (ec53842_526_1_316 (ec53842_526_1_6678 s) (ec53842_526_1_6544 s) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6597 s) (ec53842_526_1_6678 s) (ec53842_526_1_7711 s genericMarker) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec53842_526_1_6678 s) (ec53842_526_1_6597 s) (ec53842_526_1_8657 s)))) (ec53842_526_1_10366 s genericMarker)

private theorem ec53842_526_1_10381 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT (ec53842_526_1_6676 s) (ec53842_526_1_6678 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_6678 s) (ec53842_526_1_6676 s) (ec53842_526_1_10378 s genericMarker)

private theorem ec53842_526_1_10385 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7080 s p) (ec53842_526_1_7084 s p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4508 ec53842_526_1_4050) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7080 s p) (ec53842_526_1_7084 s p) ec53842_526_1_4508 ec53842_526_1_4050 (ec53842_526_1_8977 s p ec53842_526_1_1923 (ec53842_526_1_7080 s p) (ec53842_526_1_8552 s p) (ec53842_526_1_9713 s p)) (ec53842_526_1_9783 s p)

private theorem ec53842_526_1_10393 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6146 ec53842_526_1_6087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6146 ec53842_526_1_6087 Bool.false Bool.false (ec53842_526_1_10376 s p)

private theorem ec53842_526_1_10398 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4508 ec53842_526_1_4050) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10385 s p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.false (ec53842_526_1_6996 s p) (ec53842_526_1_6976 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec53842_526_1_2410 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6761 s p) (ec53842_526_1_6996 s p) (ec53842_526_1_6976 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec53842_526_1_6448 s (ec53842_526_1_6764 s p)) (ec53842_526_1_6996 s p) (ec53842_526_1_7096 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec53842_526_1_2410 s) (ec53842_526_1_6764 s p) (ec53842_526_1_6475 s) (ec53842_526_1_6936 s p) (ec53842_526_1_7096 s p) (ec53842_526_1_6443 s) (ec53842_526_1_6846 s p) (ec53842_526_1_6818 s p (ec53842_526_1_6475 s) ec53842_526_1_335 (ec53842_526_1_6475 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec53842_526_1_6475 s)))) (ec53842_526_1_6839 s p (ec53842_526_1_2410 s) (ec53842_526_1_6936 s p) (ec53842_526_1_6475 s) (ec53842_526_1_7096 s p) (ec53842_526_1_6846 s p) (ec53842_526_1_6443 s) (ec53842_526_1_6954 s p (ec53842_526_1_6475 s) (ec53842_526_1_6475 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec53842_526_1_6475 s))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec53842_526_1_6976 s p)) (ec53842_526_1_6645 s p)))

private theorem ec53842_526_1_10404 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5132 ec53842_526_1_5157) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5132 ec53842_526_1_5157 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5092 Bool.false (nat_lit 292196426123055697970069502) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec53842_526_1_1696) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec53842_526_1_169) ec53842_526_1_3567 ec53842_526_1_3940 (ec53842_526_1_8722 s b inst ec53842_526_1_1696 ec53842_526_1_3472 (nat_lit 594) (ec53842_526_1_9628 s b inst)) (ec53842_526_1_8723 s b inst ec53842_526_1_169 ec53842_526_1_3856 (nat_lit 256) (ec53842_526_1_8716 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1)) (ec53842_526_1_8726 s b inst ec53842_526_1_5111 Bool.false (nat_lit 35668509048224572506111) (ec53842_526_1_8730 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_526_1_183) ec53842_526_1_1329 ec53842_526_1_3668 ec53842_526_1_3923 (ec53842_526_1_8722 s b inst ec53842_526_1_183 ec53842_526_1_3557 (nat_lit 1048576) (ec53842_526_1_8721 s b inst ec53842_526_1_588 ec53842_526_1_183 (ec53842_526_1_7582 b inst) (ec53842_526_1_9610 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_1435 ec53842_526_1_183 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelopeRight ec53842_526_1_1329 ec53842_526_1_539 ec53842_526_1_342 ec53842_526_1_1362)).1))

private theorem ec53842_526_1_10410 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5404) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5404 Bool.false (nat_lit 499) (ec53842_526_1_10398 s p)

private theorem ec53842_526_1_10490 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10006 s p (ec53842_526_1_8978 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p))

private theorem ec53842_526_1_10495 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7084 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6497 s) (ec53842_526_1_6922 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9822 s p (ec53842_526_1_9832 s p)

private theorem ec53842_526_1_10496 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5681 ec53842_526_1_5722) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9977 s p (ec53842_526_1_8993 s p ec53842_526_1_5711 Bool.false (nat_lit 499) (ec53842_526_1_8981 s p (ec53842_526_1_7346 s p) (ec53842_526_1_7266 s p) ec53842_526_1_4843 ec53842_526_1_4735 (ec53842_526_1_8977 s p ec53842_526_1_3126 (ec53842_526_1_7346 s p) (ec53842_526_1_8864 s p) (ec53842_526_1_9545 s p)) (ec53842_526_1_8978 s p ec53842_526_1_2639 (ec53842_526_1_7266 s p) (ec53842_526_1_8712 s p) (ec53842_526_1_9636 s p)) (ec53842_526_1_7851 s p)))

private theorem ec53842_526_1_10497 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4046 ec53842_526_1_5678) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10495 s p ((ec53842_526_1_7056 s p).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_7056 s p).1 ((ec53842_526_1_6545 s).1 ec53842_526_1_6338) (ec53842_526_1_7509 s p)))

private theorem ec53842_526_1_10499 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8979 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6523 s) ec53842_526_1_512) (Nat.add ec53842_526_1_4201 ec53842_526_1_3817) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8989 s p (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_4201 ec53842_526_1_3817 (ec53842_526_1_8978 s p ec53842_526_1_1307 (ec53842_526_1_6523 s) (ec53842_526_1_7795 s p) (ec53842_526_1_9730 s p)) (ec53842_526_1_9974 s p)

private theorem ec53842_526_1_10515 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 499)) ec53842_526_1_5924) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5924 Bool.false (nat_lit 499) (ec53842_526_1_10497 s p)

private theorem ec53842_526_1_10519 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_5732 ec53842_526_1_6062) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9861 s B (ec53842_526_1_9837 s B)

private theorem ec53842_526_1_10530 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) ec53842_526_1_6277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B ec53842_526_1_6223 ec53842_526_1_6277 Bool.true Bool.true (ec53842_526_1_10519 s B)

private theorem ec53842_526_1_10538 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3867 ec53842_526_1_4274) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10490 s p (ec53842_526_1_9261 s genericMarker)

private theorem ec53842_526_1_10544 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 1610612735999999)) ec53842_526_1_5305) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5305 Bool.true (nat_lit 1610612735999999) (ec53842_526_1_10538 s genericMarker p)

private theorem ec53842_526_1_10553 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5618 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5327 ec53842_526_1_5618) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5327 ec53842_526_1_5618 Bool.true Bool.false (ec53842_526_1_10544 s genericMarker p)

private theorem ec53842_526_1_10568 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_1818 ec53842_526_1_569 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9929 s p (ec53842_526_1_9973 s p)

private theorem ec53842_526_1_10569 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3984 ec53842_526_1_3839) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10568 s p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec53842_526_1_10582 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5314 ec53842_526_1_5918) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5314 ec53842_526_1_5918 Bool.true Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5278 Bool.true (nat_lit 35668509048224572506111) (ec53842_526_1_8733 s b inst ec53842_526_1_1329 (ec53842_526_1_6866 s) ec53842_526_1_3928 ec53842_526_1_4162 (ec53842_526_1_8721 s b inst ec53842_526_1_1497 ec53842_526_1_1329 (ec53842_526_1_7798 b inst) (ec53842_526_1_9573 s b inst)) (ec53842_526_1_8716 s b inst ec53842_526_1_1928 (ec53842_526_1_6866 s) (ec53842_526_1_8194 s b inst) (ec53842_526_1_9526 s b inst)) (ec53842_526_1_1396 (nat_lit 0) (ec53842_526_1_6866 s) (ec53842_526_1_1393 (nat_lit 0) (ec53842_526_1_6647 s) (ec53842_526_1_7525 s genericMarker))))) (ec53842_526_1_10301 s b inst)

private theorem ec53842_526_1_10583 :
    ∀ (s : Nat) (p : Nat.Primes), @Eq Real (ec53842_526_1_7627 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4451 ec53842_526_1_5569) Bool.false :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8991 s p (ec53842_526_1_7627 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_7080 s p) (ec53842_526_1_7353 s p)) ec53842_526_1_4451 ec53842_526_1_5569 (ec53842_526_1_8977 s p ec53842_526_1_1740 (ec53842_526_1_7627 s p) (ec53842_526_1_8196 s p) (ec53842_526_1_9716 s p)) (ec53842_526_1_10244 s p)

private theorem ec53842_526_1_10584 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 49151)) ec53842_526_1_5187) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5187 Bool.true (nat_lit 49151) (ec53842_526_1_10569 s p)

private theorem ec53842_526_1_10590 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5605 ec53842_526_1_5023) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10201 s b inst (ec53842_526_1_8726 s b inst ec53842_526_1_4969 Bool.false (nat_lit 112203427631253388020506689151) (ec53842_526_1_8725 s b inst ec53842_526_1_1696 ec53842_526_1_174 ec53842_526_1_3472 ec53842_526_1_3598 (ec53842_526_1_9628 s b inst) (ec53842_526_1_8716 s b inst ec53842_526_1_814 ec53842_526_1_174 (ec53842_526_1_7628 b inst) (ec53842_526_1_9601 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)))

private theorem ec53842_526_1_10598 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_5244 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5232 ec53842_526_1_5244) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5232 ec53842_526_1_5244 Bool.true Bool.true (ec53842_526_1_10584 s p)

private theorem ec53842_526_1_10601 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6115 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6007 ec53842_526_1_6115) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6007 ec53842_526_1_6115 Bool.false Bool.false (ec53842_526_1_10590 s b inst)

private theorem ec53842_526_1_10619 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3941 ec53842_526_1_4008) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10105 s p (ec53842_526_1_10005 s p)

private theorem ec53842_526_1_10636 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5684 ec53842_526_1_5704) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10131 s genericMarker b inst (ec53842_526_1_10039 s genericMarker b inst)

private theorem ec53842_526_1_10643 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_5856 ec53842_526_1_5949) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_10227 s B (ec53842_526_1_9886 s B)

private theorem ec53842_526_1_10652 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) ec53842_526_1_6281 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B ec53842_526_1_6205 ec53842_526_1_6281 Bool.true Bool.true (ec53842_526_1_10643 s B)

private theorem ec53842_526_1_10665 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT ec53842_526_1_513 ec53842_526_1_3341 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9927 s p (ec53842_526_1_10257 s p)

private theorem ec53842_526_1_10666 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_3821 ec53842_526_1_5534) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10665 s p ec53842_526_1_6360

private theorem ec53842_526_1_10667 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 4915199)) ec53842_526_1_5825) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5825 Bool.true (nat_lit 4915199) (ec53842_526_1_10666 s p)

private theorem ec53842_526_1_10669 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4667 ec53842_526_1_4924) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6676 s) (ec53842_526_1_6678 s) ec53842_526_1_4667 ec53842_526_1_4924 (ec53842_526_1_8985 s p (ec53842_526_1_6544 s) ec53842_526_1_4617 (nat_lit 2) (ec53842_526_1_8977 s p ec53842_526_1_2216 (ec53842_526_1_6544 s) (ec53842_526_1_8661 s p) (ec53842_526_1_9693 s p))) (ec53842_526_1_9466 s p) (ec53842_526_1_10381 s genericMarker)

private theorem ec53842_526_1_10673 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5176 ec53842_526_1_5896) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5176 ec53842_526_1_5896 Bool.false Bool.false (ec53842_526_1_8726 s b inst ec53842_526_1_5134 Bool.false (nat_lit 37401142543751129340168896383) (ec53842_526_1_8725 s b inst (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec53842_526_1_169) ec53842_526_1_175 ec53842_526_1_3883 ec53842_526_1_3715 (ec53842_526_1_8722 s b inst ec53842_526_1_169 ec53842_526_1_3816 (nat_lit 2) (ec53842_526_1_8721 s b inst ec53842_526_1_1327 ec53842_526_1_169 (ec53842_526_1_7718 b inst) (ec53842_526_1_9584 s b inst))) (ec53842_526_1_8716 s b inst ec53842_526_1_1098 ec53842_526_1_175 (ec53842_526_1_7685 b inst) (ec53842_526_1_9593 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec53842_526_1_10404 s b inst)

private theorem ec53842_526_1_10675 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 424)) ec53842_526_1_5719) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5719 Bool.true (nat_lit 424) (ec53842_526_1_10669 s genericMarker p)

private theorem ec53842_526_1_10682 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6195 ec53842_526_1_6189) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10179 s b inst (ec53842_526_1_10213 s b inst)

private theorem ec53842_526_1_10703 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5573 ec53842_526_1_5642) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10303 s p (ec53842_526_1_10153 s p)

private theorem ec53842_526_1_10713 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5686 ec53842_526_1_5427) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9921 s p (ec53842_526_1_10410 s p)

private theorem ec53842_526_1_10729 :
    ∀ (s : Nat) (p : Nat.Primes), @LT.lt Real Real.instLT (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4347 ec53842_526_1_5284) Bool.true :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8982 s p (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_4347 ec53842_526_1_5284 (ec53842_526_1_8985 s p (ec53842_526_1_6726 s) ec53842_526_1_4293 (nat_lit 65536) (ec53842_526_1_8977 s p ec53842_526_1_1407 (ec53842_526_1_6726 s) (ec53842_526_1_7909 s p) (ec53842_526_1_9727 s p))) (ec53842_526_1_10499 s p)

private theorem ec53842_526_1_10730 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_4347 ec53842_526_1_5284) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10729 s p (ec53842_526_1_7805 s genericMarker)

private theorem ec53842_526_1_10733 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ (nat_lit 24575999999)) ec53842_526_1_5773) Bool.true :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p ec53842_526_1_5773 Bool.true (nat_lit 24575999999) (ec53842_526_1_10730 s genericMarker p)

private theorem ec53842_526_1_10735 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6234 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5783 ec53842_526_1_6234) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5783 ec53842_526_1_6234 Bool.true Bool.true (ec53842_526_1_10733 s genericMarker p)

private theorem ec53842_526_1_10744 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5827 ec53842_526_1_6137) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_5827 ec53842_526_1_6137 Bool.true Bool.true (ec53842_526_1_8726 s b inst ec53842_526_1_5820 Bool.true (nat_lit 12671) (ec53842_526_1_8733 s b inst (ec53842_526_1_6830 s) (ec53842_526_1_6705 s) ec53842_526_1_4663 ec53842_526_1_5282 (ec53842_526_1_8722 s b inst (ec53842_526_1_6675 s) ec53842_526_1_4608 (nat_lit 65536) (ec53842_526_1_8721 s b inst ec53842_526_1_2985 (ec53842_526_1_6675 s) (ec53842_526_1_8685 s b inst) (ec53842_526_1_8719 s b inst))) (ec53842_526_1_8734 s b inst (ec53842_526_1_6480 s) ec53842_526_1_512 ec53842_526_1_4570 ec53842_526_1_3334 (ec53842_526_1_8716 s b inst ec53842_526_1_2862 (ec53842_526_1_6480 s) (ec53842_526_1_8676 s b inst) (ec53842_526_1_9129 s b inst)) (ec53842_526_1_9660 s b inst)) (ec53842_526_1_7179 s))) (ec53842_526_1_10636 s genericMarker b inst)

private theorem ec53842_526_1_10746 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5685 ec53842_526_1_6139) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_9970 s p (ec53842_526_1_10496 s p)

private theorem ec53842_526_1_10748 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6228 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6257 ec53842_526_1_6228) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6257 ec53842_526_1_6228 Bool.true Bool.true (ec53842_526_1_10744 s genericMarker b inst)

private theorem ec53842_526_1_10754 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6249 ec53842_526_1_6287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6249 ec53842_526_1_6287 Bool.false Bool.false (ec53842_526_1_10746 s p)

private theorem ec53842_526_1_10785 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5327 ec53842_526_1_5618) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10553 s genericMarker p (ec53842_526_1_10189 s p)

private theorem ec53842_526_1_10790 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6114 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6054 ec53842_526_1_6114) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6054 ec53842_526_1_6114 Bool.true Bool.true (ec53842_526_1_10785 s genericMarker p)

private theorem ec53842_526_1_10805 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5996 ec53842_526_1_5934) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10316 s p (ec53842_526_1_10515 s p)

private theorem ec53842_526_1_10806 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_5594 ec53842_526_1_6142) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10238 s b inst inst_1 hb (ec53842_526_1_10582 s genericMarker b inst)

private theorem ec53842_526_1_10808 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6315 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6245 ec53842_526_1_6315 Bool.true Bool.false (ec53842_526_1_10806 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_10839 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5564 ec53842_526_1_5728) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10332 s genericMarker p (ec53842_526_1_10675 s genericMarker p)

private theorem ec53842_526_1_10850 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5490 ec53842_526_1_6093) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10371 s p (ec53842_526_1_10703 s p)

private theorem ec53842_526_1_10853 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5232 ec53842_526_1_5244) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10598 s p (ec53842_526_1_10619 s p)

private theorem ec53842_526_1_10854 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6146 ec53842_526_1_6087) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10393 s p (ec53842_526_1_10713 s p)

private theorem ec53842_526_1_10858 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5935 ec53842_526_1_6212) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_5935 ec53842_526_1_6212 Bool.true Bool.false (ec53842_526_1_10853 s p)

private theorem ec53842_526_1_10897 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6007 ec53842_526_1_6115) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_10601 s b inst (ec53842_526_1_10673 s b inst)

private theorem ec53842_526_1_10898 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6337 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6270 ec53842_526_1_6337) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6270 ec53842_526_1_6337 Bool.false Bool.true (ec53842_526_1_10897 s b inst)

private theorem ec53842_526_1_10946 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8641 s B

private theorem ec53842_526_1_10948 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9256 s genericMarker

private theorem ec53842_526_1_10949 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8633 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8647 s B

private theorem ec53842_526_1_10950 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8645 s B

private theorem ec53842_526_1_10951 :
    ∀ (s : Nat) (B : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6610 s) → @LE.le Real Real.instLE (ec53842_526_1_6610 s) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7148 s B) → @LE.le Real Real.instLE (ec53842_526_1_7148 s B) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6610 s) (ec53842_526_1_7148 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6610 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7148 s B)))))))))))))) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_7456 s B

private theorem ec53842_526_1_10952 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8638 s B

private theorem ec53842_526_1_10954 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 316912650057057350391355958890400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 316912650057057350391355958890400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 316912650057057350391355958890400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2114 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8637 s B

private theorem ec53842_526_1_10955 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) ec53842_526_1_1626 (ec53842_526_1_8393 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9246 s B

private theorem ec53842_526_1_10956 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8633 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8644 s B

private theorem ec53842_526_1_10958 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 38685626227668133592694821200) ec53842_526_1_1116 (ec53842_526_1_7707 s) (Nat.add ec53842_526_1_5190 ec53842_526_1_5817) (ec53842_526_1_7758 s ec53842_526_1_5190 ec53842_526_1_5817 Bool.true Bool.true (ec53842_526_1_7758 s ec53842_526_1_4002 ec53842_526_1_3785 Bool.false Bool.true (ec53842_526_1_7767 s ec53842_526_1_3915 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7743 s) (ec53842_526_1_6633 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6712 s) ec53842_526_1_1796) ec53842_526_1_1668 ec53842_526_1_2881 (ec53842_526_1_7740 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_7763 s (ec53842_526_1_6712 s) ec53842_526_1_1796 ec53842_526_1_1541 ec53842_526_1_1551 (ec53842_526_1_7735 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s ec53842_526_1_1638 ec53842_526_1_1381 (nat_lit 1) (ec53842_526_1_7735 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s)))) (ec53842_526_1_316 (ec53842_526_1_6496 s) (ec53842_526_1_6479 s) ((ec53842_526_1_6897 s).1 (ec53842_526_1_7362 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 316912650057057350391355958890400) ec53842_526_1_2114 (ec53842_526_1_8627 s B) (Nat.add ec53842_526_1_6205 ec53842_526_1_6281) (ec53842_526_1_6496 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_6479 s)) (ec53842_526_1_2156 ec53842_526_1_984) (Nat.mul (nat_lit 2) ec53842_526_1_3541) (ec53842_526_1_10952 s B ec53842_526_1_984 (ec53842_526_1_6496 s) (ec53842_526_1_7701 s) (ec53842_526_1_9429 s B)) (ec53842_526_1_10950 s B (ec53842_526_1_6479 s) ec53842_526_1_3541 (nat_lit 2) (ec53842_526_1_10954 s B ec53842_526_1_1935 (ec53842_526_1_6479 s) (ec53842_526_1_8614 s B) (ec53842_526_1_8636 s B))) (nat_lit 99) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10652 s B (ec53842_526_1_10296 s genericMarker B hB (ec53842_526_1_10949 s B ec53842_526_1_5449 ec53842_526_1_5796 Bool.false Bool.true (ec53842_526_1_10946 s B ec53842_526_1_5418 Bool.false (nat_lit 99) (ec53842_526_1_8646 s B (ec53842_526_1_10945 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B)) ec53842_526_1_3313 ec53842_526_1_4865 (ec53842_526_1_10954 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_6791 s) (ec53842_526_1_10947 s B) ec53842_526_1_3419 ec53842_526_1_3458 (ec53842_526_1_10952 s B ec53842_526_1_1626 (ec53842_526_1_6791 s) (ec53842_526_1_8393 s B) (ec53842_526_1_9172 s B)) (ec53842_526_1_10952 s B ec53842_526_1_1807 (ec53842_526_1_10947 s B) (ec53842_526_1_8548 s B) (ec53842_526_1_9065 s B))) ((ec53842_526_1_10951 s B).2.2.2.2.2.2.2.2.2.2.1 ((ec53842_526_1_10951 s B).1 (ec53842_526_1_6566 s).1 (ec53842_526_1_7892 s B hB))))) (ec53842_526_1_10949 s B ec53842_526_1_4411 ec53842_526_1_5315 Bool.true Bool.false (ec53842_526_1_10946 s B ec53842_526_1_4311 Bool.true (nat_lit 4294967295999) (ec53842_526_1_8639 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2312 ec53842_526_1_3089 (ec53842_526_1_10950 s B ec53842_526_1_335 ec53842_526_1_2196 (nat_lit 18446744073709551616) (ec53842_526_1_10954 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 316912650057057350391355958890400)) (ec53842_526_1_9520 s B))) (ec53842_526_1_10952 s B ec53842_526_1_1339 (ec53842_526_1_6726 s) (ec53842_526_1_7916 s) (ec53842_526_1_9358 s B)) (ec53842_526_1_10948 s genericMarker))) (ec53842_526_1_10946 s B ec53842_526_1_5272 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8633 s B) (ec53842_526_1_10953 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_10945 s B) ec53842_526_1_1796) ec53842_526_1_3234 ec53842_526_1_4622 (ec53842_526_1_10954 s B ec53842_526_1_1501 (ec53842_526_1_10953 s B) (ec53842_526_1_7985 s) (ec53842_526_1_9310 s B)) (ec53842_526_1_10956 s B (ec53842_526_1_10945 s B) ec53842_526_1_1796 ec53842_526_1_3283 ec53842_526_1_2787 (ec53842_526_1_10952 s B ec53842_526_1_1593 (ec53842_526_1_10945 s B) (ec53842_526_1_10957 s B) (ec53842_526_1_10955 s B)) (ec53842_526_1_8643 s B ec53842_526_1_1638 ec53842_526_1_2588 (nat_lit 1) (ec53842_526_1_10952 s B ec53842_526_1_396 ec53842_526_1_1638 (ec53842_526_1_7488 s) (ec53842_526_1_9478 s B)))) (ec53842_526_1_316 (ec53842_526_1_6750 s B) (ec53842_526_1_7401 s B) (ec53842_526_1_7370 s B hB) h))))))))))) (ec53842_526_1_7758 s ec53842_526_1_1613 ec53842_526_1_2788 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_1472 Bool.true (nat_lit 9671406556917033389260799929) (ec53842_526_1_7764 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1243 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7743 s)) (ec53842_526_1_9049 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec53842_526_1_7764 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1579 ec53842_526_1_1378 (ec53842_526_1_7756 s ec53842_526_1_1638 ec53842_526_1_1385 (nat_lit 100) (ec53842_526_1_7740 s ec53842_526_1_19 ec53842_526_1_1638 ec53842_526_1_890 (ec53842_526_1_8962 s))) (ec53842_526_1_7800 s (nat_lit 70) (ec53842_526_1_9049 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2))) (ec53842_526_1_7758 s ec53842_526_1_4833 ec53842_526_1_5145 Bool.false Bool.true (ec53842_526_1_7758 s ec53842_526_1_3362 ec53842_526_1_3435 Bool.false Bool.false (ec53842_526_1_7767 s ec53842_526_1_3185 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7743 s) (ec53842_526_1_6712 s) (ec53842_526_1_6673 s) ec53842_526_1_1558 ec53842_526_1_1890 (ec53842_526_1_7740 s ec53842_526_1_293 (ec53842_526_1_6712 s) ec53842_526_1_2731 (ec53842_526_1_8907 s)) (ec53842_526_1_7774 s (ec53842_526_1_6523 s) ec53842_526_1_1738 (nat_lit 10) (ec53842_526_1_8732 s)) (ec53842_526_1_6966 s))) (ec53842_526_1_7767 s ec53842_526_1_3279 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7743 s) (ec53842_526_1_6637 s) (ec53842_526_1_6633 s) ec53842_526_1_1882 ec53842_526_1_1632 (ec53842_526_1_7756 s (ec53842_526_1_6523 s) ec53842_526_1_1753 (nat_lit 90) (ec53842_526_1_7740 s ec53842_526_1_614 (ec53842_526_1_6523 s) (ec53842_526_1_7429 s) (ec53842_526_1_8561 s))) (ec53842_526_1_7735 s ec53842_526_1_407 (ec53842_526_1_6633 s) (ec53842_526_1_7020 s) (ec53842_526_1_8736 s)) (ec53842_526_1_6964 s)))) (ec53842_526_1_7758 s ec53842_526_1_4246 ec53842_526_1_3274 Bool.true Bool.true (ec53842_526_1_7767 s ec53842_526_1_4148 Bool.true (nat_lit 7999) (ec53842_526_1_7764 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2123 ec53842_526_1_3030 (ec53842_526_1_7756 s (ec53842_526_1_6726 s) ec53842_526_1_1934 (nat_lit 65536) (ec53842_526_1_7740 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s))) (ec53842_526_1_7763 s (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1738 ec53842_526_1_1403 (ec53842_526_1_8732 s) (ec53842_526_1_7800 s (nat_lit 1048576) (ec53842_526_1_9049 s))) (ec53842_526_1_7727 s genericMarker))) (ec53842_526_1_7767 s ec53842_526_1_3097 Bool.true (nat_lit 524287999) (ec53842_526_1_7764 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1408 ec53842_526_1_1957 (ec53842_526_1_7756 s ec53842_526_1_335 ec53842_526_1_1343 (nat_lit 18446744073709551616) (ec53842_526_1_7740 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38685626227668133592694821200)) (ec53842_526_1_9025 s))) (ec53842_526_1_7735 s ec53842_526_1_939 (ec53842_526_1_6726 s) (ec53842_526_1_7596 s) (ec53842_526_1_7753 s)) (ec53842_526_1_10948 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_10960 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → (@LT.lt Real Real.instLT (ec53842_526_1_7493 s B) (ec53842_526_1_6750 s B) → False) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.splitGuard (ec53842_526_1_6750 s B) (ec53842_526_1_7493 s B) (ec53842_526_1_10958 s genericMarker B hB)

private theorem ec53842_526_1_10969 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6245 ec53842_526_1_6315) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_10808 s genericMarker b inst inst_1 hb (ec53842_526_1_10682 s b inst)

private theorem ec53842_526_1_10970 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) ec53842_526_1_6368 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_8724 s b inst ec53842_526_1_6355 ec53842_526_1_6368 Bool.true Bool.true (ec53842_526_1_10969 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_10979 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5783 ec53842_526_1_6234) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10735 s genericMarker p (ec53842_526_1_10805 s p)

private theorem ec53842_526_1_10996 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6054 ec53842_526_1_6114) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ ec53842_526_1_10790 s genericMarker p (ec53842_526_1_10839 s genericMarker p)

private theorem ec53842_526_1_10998 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6249 ec53842_526_1_6287) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10754 s p (ec53842_526_1_10854 s p)

private theorem ec53842_526_1_11004 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_5935 ec53842_526_1_6212) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_10858 s p (ec53842_526_1_10850 s p)

private theorem ec53842_526_1_11005 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6345 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6294 ec53842_526_1_6345) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6294 ec53842_526_1_6345 Bool.true Bool.false (ec53842_526_1_11004 s p)

private theorem ec53842_526_1_11019 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8061 s B

private theorem ec53842_526_1_11020 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_9256 s genericMarker

private theorem ec53842_526_1_11021 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8603 s B

private theorem ec53842_526_1_11023 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8770 s B

private theorem ec53842_526_1_11025 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8771 s B

private theorem ec53842_526_1_11026 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8054 s B

private theorem ec53842_526_1_11027 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_7362 s genericMarker

private theorem ec53842_526_1_11029 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8604 s B

private theorem ec53842_526_1_11031 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8056 s B

private theorem ec53842_526_1_11032 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8602 s B

private theorem ec53842_526_1_11034 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8608 s B

private theorem ec53842_526_1_11035 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8066 s B

private theorem ec53842_526_1_11037 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8990 s B

private theorem ec53842_526_1_11039 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9446 s B

private theorem ec53842_526_1_11042 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9149 s B

private theorem ec53842_526_1_11043 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8074 s B

private theorem ec53842_526_1_11044 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_9058 s B

private theorem ec53842_526_1_11045 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8607 s B

private theorem ec53842_526_1_11047 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8597 s B

private theorem ec53842_526_1_11050 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_8593 s B

private theorem ec53842_526_1_11051 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_7370 s B hB

private theorem ec53842_526_1_11052 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11049 s B) (ec53842_526_1_11048 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11048 s B) (ec53842_526_1_11049 s B) h

private theorem ec53842_526_1_11053 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_140 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_11027 s genericMarker

private theorem ec53842_526_1_11057 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11026 s B

private theorem ec53842_526_1_11059 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_203 (ec53842_526_1_7606 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11037 s B

private theorem ec53842_526_1_11060 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11019 s B

private theorem ec53842_526_1_11061 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11021 s B

private theorem ec53842_526_1_11062 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_1801 (ec53842_526_1_8527 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11042 s B

private theorem ec53842_526_1_11063 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) ec53842_526_1_839 (ec53842_526_1_7912 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11039 s B

private theorem ec53842_526_1_11064 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_455 (ec53842_526_1_7702 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11025 s B

private theorem ec53842_526_1_11065 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11050 s B

private theorem ec53842_526_1_11066 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11029 s B

private theorem ec53842_526_1_11067 :
    ∀ (s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (ec53842_526_1_7557 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_703 ec53842_526_1_455) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11023 s B

private theorem ec53842_526_1_11068 :
    ∀ (s : Nat) (B : Real) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11034 s B

private theorem ec53842_526_1_11070 :
    ∀ (s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) ec53842_526_1_110 (ec53842_526_1_7511 s B) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11044 s B

private theorem ec53842_526_1_11073 :
    ∀ (s : Nat) (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8049 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11035 s B

private theorem ec53842_526_1_11074 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_703 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11031 s B

private theorem ec53842_526_1_11075 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → @LT.lt Real Real.instLT ec53842_526_1_543 (ec53842_526_1_6726 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) ↦ ec53842_526_1_11020 s genericMarker

private theorem ec53842_526_1_11079 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8596 s B) (Nat.add k l) Bool.true :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11032 s B

private theorem ec53842_526_1_11081 :
    ∀ (s : Nat) (B : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8049 s B) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11043 s B

private theorem ec53842_526_1_11082 :
    ∀ (s : Nat) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_526_1_8596 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11045 s B

private theorem ec53842_526_1_11083 :
    ∀ (s : Nat) (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 475368975085586025587033899021110800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 475368975085586025587033899021110800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 475368975085586025587033899021110800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_2022 d) :=
  fun (s : Nat) (B : Real) ↦ ec53842_526_1_11047 s B

private theorem ec53842_526_1_11084 :
    ∀ (s : Nat) (B : Real), Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → @LT.lt Real Real.instLT (ec53842_526_1_11049 s B) (ec53842_526_1_11048 s B) :=
  fun (s : Nat) (B : Real) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ ec53842_526_1_11052 s B h

private theorem ec53842_526_1_11085 :
    ∀ (s : Nat) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6589 s) B) :=
  fun (s : Nat) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ ec53842_526_1_11051 s B hB

private theorem ec53842_526_1_11086 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (h : Not (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) ↦ ec53842_526_1_10960 s genericMarker B hB fun (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec53842_526_1_11022 s B) (ec53842_526_1_11049 s B)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3802825035503772799794651732738048100) ec53842_526_1_1499 (ec53842_526_1_7831 s) (Nat.add ec53842_526_1_5758 ec53842_526_1_6129) (ec53842_526_1_7900 s ec53842_526_1_5758 ec53842_526_1_6129 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_4603 ec53842_526_1_5120 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3873 ec53842_526_1_1832 Bool.true Bool.true (ec53842_526_1_7888 s ec53842_526_1_3720 Bool.true (nat_lit 24) (ec53842_526_1_7896 s ec53842_526_1_3673 (ec53842_526_1_6523 s) ec53842_526_1_2037 ec53842_526_1_2170 (ec53842_526_1_7869 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) (ec53842_526_1_8968 s) (ec53842_526_1_7391 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_1684 Bool.true (nat_lit 950706258875943199072518024050769919) (ec53842_526_1_7896 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_1539 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7879 s)) (ec53842_526_1_9139 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7900 s ec53842_526_1_3359 ec53842_526_1_4121 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3210 Bool.true (nat_lit 262143) (ec53842_526_1_7896 s ec53842_526_1_1818 ec53842_526_1_569 ec53842_526_1_1817 ec53842_526_1_1623 (ec53842_526_1_7889 s ec53842_526_1_1638 ec53842_526_1_1660 (nat_lit 100) (ec53842_526_1_7869 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s))) (ec53842_526_1_7918 s (nat_lit 70) (ec53842_526_1_9139 s)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)) (ec53842_526_1_7888 s ec53842_526_1_4025 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7879 s) (ec53842_526_1_6669 s) (ec53842_526_1_6650 s) ec53842_526_1_2371 ec53842_526_1_2458 (ec53842_526_1_7889 s (ec53842_526_1_6523 s) ec53842_526_1_2230 (nat_lit 30000) (ec53842_526_1_7869 s ec53842_526_1_872 (ec53842_526_1_6523 s) (ec53842_526_1_7386 s) (ec53842_526_1_8866 s))) (ec53842_526_1_7875 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_6959 s))))) (ec53842_526_1_7900 s ec53842_526_1_5409 ec53842_526_1_5834 Bool.true Bool.true (ec53842_526_1_7900 s ec53842_526_1_3798 ec53842_526_1_4683 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_3618 Bool.false (nat_lit 24) (ec53842_526_1_7904 s ec53842_526_1_1905 ec53842_526_1_3673 ec53842_526_1_2024 ec53842_526_1_2073 (ec53842_526_1_7889 s ec53842_526_1_1804 ec53842_526_1_1925 (nat_lit 1048576) (ec53842_526_1_7869 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7875 s ec53842_526_1_718 ec53842_526_1_3673 (ec53842_526_1_7195 s) (ec53842_526_1_8970 s)) ec53842_526_1_6110)) (ec53842_526_1_7888 s ec53842_526_1_4600 Bool.true (nat_lit 786405785574) (ec53842_526_1_7896 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_2497 ec53842_526_1_3440 (ec53842_526_1_7889 s (ec53842_526_1_6726 s) ec53842_526_1_2393 (nat_lit 65536) (ec53842_526_1_7869 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s))) (ec53842_526_1_7937 s ec53842_526_1_512 ec53842_526_1_2170 ec53842_526_1_1629 (ec53842_526_1_8968 s) (ec53842_526_1_7918 s (nat_lit 1048576) (ec53842_526_1_9139 s))) (ec53842_526_1_7727 s genericMarker)))) (ec53842_526_1_7900 s ec53842_526_1_4540 ec53842_526_1_5365 Bool.false Bool.true (ec53842_526_1_7888 s ec53842_526_1_4436 Bool.false (nat_lit 26214399) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_7879 s) (ec53842_526_1_6723 s) (ec53842_526_1_6631 s) ec53842_526_1_1765 ec53842_526_1_3607 (ec53842_526_1_7869 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7937 s ec53842_526_1_1804 ec53842_526_1_2170 ec53842_526_1_1892 (ec53842_526_1_8968 s) (ec53842_526_1_7875 s ec53842_526_1_427 ec53842_526_1_1804 (ec53842_526_1_7006 s) (ec53842_526_1_9043 s))) (ec53842_526_1_7028 s (ec53842_526_1_6624 s (ec53842_526_1_11053 s genericMarker) ec53842_526_1_6342)))) (ec53842_526_1_7900 s ec53842_526_1_3675 ec53842_526_1_4583 Bool.true Bool.false (ec53842_526_1_7888 s ec53842_526_1_3584 Bool.true (nat_lit 51537889563443199) (ec53842_526_1_7896 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1622 ec53842_526_1_2368 (ec53842_526_1_7889 s ec53842_526_1_335 ec53842_526_1_1528 (nat_lit 18446744073709551616) (ec53842_526_1_7869 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3802825035503772799794651732738048100)) (ec53842_526_1_9127 s))) (ec53842_526_1_7875 s ec53842_526_1_1158 (ec53842_526_1_6726 s) (ec53842_526_1_7574 s) (ec53842_526_1_8632 s)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_7888 s ec53842_526_1_4502 Bool.false (nat_lit 26214399) (ec53842_526_1_7904 s (ec53842_526_1_6650 s) (ec53842_526_1_6887 s) ec53842_526_1_2457 ec53842_526_1_3305 (ec53842_526_1_7869 s ec53842_526_1_1276 (ec53842_526_1_6650 s) (ec53842_526_1_7689 s) (ec53842_526_1_7873 s)) (ec53842_526_1_7884 s (ec53842_526_1_6723 s) ec53842_526_1_1796 ec53842_526_1_1725 ec53842_526_1_1772 (ec53842_526_1_7875 s ec53842_526_1_282 (ec53842_526_1_6723 s) ec53842_526_1_2747 (ec53842_526_1_9068 s)) (ec53842_526_1_7902 s ec53842_526_1_1638 ec53842_526_1_1642 (nat_lit 1) (ec53842_526_1_7875 s ec53842_526_1_75 ec53842_526_1_1638 ec53842_526_1_1000 (ec53842_526_1_9111 s)))) (ec53842_526_1_6604 s (ec53842_526_1_6500 s) (ec53842_526_1_6941 s (ec53842_526_1_11053 s genericMarker)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 475368975085586025587033899021110800) ec53842_526_1_2022 (ec53842_526_1_8588 s B) (Nat.add ec53842_526_1_6223 ec53842_526_1_6277) (ec53842_526_1_6502 s) (ec53842_526_1_6663 s) ec53842_526_1_3339 (Nat.mul (nat_lit 2) ec53842_526_1_2383) (ec53842_526_1_9284 s B) (ec53842_526_1_11066 s B (ec53842_526_1_6500 s) ec53842_526_1_2383 (nat_lit 2) (ec53842_526_1_11083 s B ec53842_526_1_111 (ec53842_526_1_6500 s) ec53842_526_1_827 (ec53842_526_1_9499 s B))) (nat_lit 49) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_10530 s B (ec53842_526_1_11061 s B ec53842_526_1_6075 ec53842_526_1_6107 Bool.true Bool.true (ec53842_526_1_11061 s B ec53842_526_1_4539 ec53842_526_1_5910 Bool.true Bool.true (ec53842_526_1_11068 s B ec53842_526_1_4467 Bool.true (nat_lit 99) (ec53842_526_1_11079 s B (ec53842_526_1_11055 s B) (ec53842_526_1_11071 s B) ec53842_526_1_2982 ec53842_526_1_2704 (ec53842_526_1_11083 s B ec53842_526_1_1192 (ec53842_526_1_11055 s B) (ec53842_526_1_7971 s B) (ec53842_526_1_9384 s B)) (ec53842_526_1_11065 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_6928 s B (ec53842_526_1_11072 s B) (ec53842_526_1_11084 s B h) (ec53842_526_1_11085 s B hB)))) (ec53842_526_1_9980 s genericMarker B hB)) (ec53842_526_1_11061 s B ec53842_526_1_5435 ec53842_526_1_5751 Bool.false Bool.true (ec53842_526_1_11068 s B ec53842_526_1_5406 Bool.false (nat_lit 99) (ec53842_526_1_8605 s B (ec53842_526_1_11080 s B) (ec53842_526_1_6840 s B) ec53842_526_1_3378 ec53842_526_1_4820 (ec53842_526_1_11083 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_6510 s) (ec53842_526_1_6445 B) ec53842_526_1_3459 ec53842_526_1_3182 (ec53842_526_1_11065 s B ec53842_526_1_1801 (ec53842_526_1_6510 s) (ec53842_526_1_8527 s B) (ec53842_526_1_9047 s B)) (ec53842_526_1_11065 s B ec53842_526_1_1413 (ec53842_526_1_6445 B) (ec53842_526_1_8230 s B) (ec53842_526_1_9283 s B))) (ec53842_526_1_7598 s B hB))) (ec53842_526_1_11061 s B ec53842_526_1_4302 ec53842_526_1_5236 Bool.true Bool.false (ec53842_526_1_11068 s B ec53842_526_1_4194 Bool.true (nat_lit 6442450943999999) (ec53842_526_1_11079 s B ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_2403 ec53842_526_1_2908 (ec53842_526_1_11066 s B ec53842_526_1_335 ec53842_526_1_2239 (nat_lit 18446744073709551616) (ec53842_526_1_11083 s B (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 475368975085586025587033899021110800)) (ec53842_526_1_9507 s B))) (ec53842_526_1_11065 s B ec53842_526_1_839 (ec53842_526_1_6726 s) (ec53842_526_1_7912 s B) (ec53842_526_1_9415 s B)) (ec53842_526_1_11075 s genericMarker))) (ec53842_526_1_11068 s B ec53842_526_1_5195 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_8596 s B) (ec53842_526_1_11071 s B) (ec53842_526_1_6784 s B ec53842_526_1_1796) ec53842_526_1_2792 ec53842_526_1_4598 (ec53842_526_1_11083 s B ec53842_526_1_733 (ec53842_526_1_11071 s B) (ec53842_526_1_7423 s) (ec53842_526_1_11063 s B)) (ec53842_526_1_11082 s B (ec53842_526_1_11080 s B) ec53842_526_1_1796 ec53842_526_1_3386 ec53842_526_1_2683 (ec53842_526_1_11065 s B ec53842_526_1_1647 (ec53842_526_1_11080 s B) (ec53842_526_1_11069 s B) (ec53842_526_1_11062 s B)) (ec53842_526_1_8599 s B ec53842_526_1_1638 ec53842_526_1_2544 (nat_lit 1) (ec53842_526_1_11065 s B ec53842_526_1_227 ec53842_526_1_1638 (ec53842_526_1_6891 s) (ec53842_526_1_9484 s B)))) (ec53842_526_1_316 (ec53842_526_1_11072 s B) (ec53842_526_1_11076 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11056 s B) (ec53842_526_1_11085 s B hB)) (ec53842_526_1_11084 s B h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 28) ec53842_526_1_703 (ec53842_526_1_8020 s B) (Nat.add ec53842_526_1_2512 ec53842_526_1_4354) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec53842_526_1_11076 s B)) ec53842_526_1_1405 (Nat.mul (nat_lit 2) ec53842_526_1_1124) (ec53842_526_1_11067 s B) (ec53842_526_1_11073 s B (ec53842_526_1_11076 s B) ec53842_526_1_1124 (nat_lit 2) (ec53842_526_1_11074 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec53842_526_1_11081 s B ec53842_526_1_2512 ec53842_526_1_4354 Bool.true Bool.true (ec53842_526_1_11060 s B (ec53842_526_1_11056 s B) (ec53842_526_1_11072 s B) ec53842_526_1_1350 ec53842_526_1_1405 (ec53842_526_1_11074 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) (ec53842_526_1_11067 s B) (ec53842_526_1_11084 s B h)) (ec53842_526_1_11081 s B ec53842_526_1_3271 ec53842_526_1_2229 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec53842_526_1_11078 s B) ec53842_526_1_3109 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec53842_526_1_11078 s B) (ec53842_526_1_11072 s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)) ec53842_526_1_1421 ec53842_526_1_1973 (ec53842_526_1_11074 s B ec53842_526_1_455 (ec53842_526_1_11072 s B) (ec53842_526_1_7702 s B) (ec53842_526_1_8055 s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_11078 s B) (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B) ec53842_526_1_885 ec53842_526_1_1106 (ec53842_526_1_11057 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B)) (ec53842_526_1_11057 s B ec53842_526_1_110 (ec53842_526_1_11076 s B) (ec53842_526_1_11058 s B) (ec53842_526_1_11059 s B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec53842_526_1_11077 s B) (ec53842_526_1_11076 s B)))) (ec53842_526_1_11060 s B (ec53842_526_1_11022 s B) (ec53842_526_1_11056 s B) ec53842_526_1_1138 ec53842_526_1_1283 (ec53842_526_1_11073 s B (ec53842_526_1_11077 s B) ec53842_526_1_971 (nat_lit 2) (ec53842_526_1_11074 s B (nat_lit 1) (ec53842_526_1_11077 s B) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec53842_526_1_11070 s B))) (ec53842_526_1_11057 s B ec53842_526_1_203 (ec53842_526_1_11056 s B) (ec53842_526_1_11054 s B) (ec53842_526_1_11064 s B)) h_1))))))))))))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11087 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7566 s B (ec53842_526_1_6750 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Classical.byContradiction (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (ec53842_526_1_11086 s genericMarker B hB)

private theorem ec53842_526_1_11088 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) ↦ @Eq.mpr (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B)) (@id (@Eq Prop (ec53842_526_1_7163 s p B (ec53842_526_1_6478 s B)) (ec53842_526_1_7566 s B (ec53842_526_1_6750 s B))) (@ec53842_526_1_117 (ec53842_526_1_7163 s p B) (ec53842_526_1_7566 s B) (ec53842_526_1_6478 s B) (ec53842_526_1_6750 s B) (@ec53842_526_1_178 (ec53842_526_1_7107 s p B) (ec53842_526_1_7557 s B) ec53842_526_1_16 (@ec53842_526_1_29 (ec53842_526_1_6953 s p B) (ec53842_526_1_7461 s B) (@ec53842_526_1_170 (ec53842_526_1_6873 s p B) (ec53842_526_1_7401 s B) ec53842_526_1_383 (@ec53842_526_1_91 (ec53842_526_1_6429 s B) (ec53842_526_1_7148 s B) (ec53842_526_1_6653 s) (ec53842_526_1_8263 s B))) (ec53842_526_1_6486 s B))) (ec53842_526_1_7503 s B))) (ec53842_526_1_11087 s genericMarker B hB)

private theorem ec53842_526_1_11098 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6294 ec53842_526_1_6345) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_11005 s p (ec53842_526_1_10998 s p)

private theorem ec53842_526_1_11099 :
    ∀ (s : Nat) (p : Nat.Primes), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) ec53842_526_1_6382 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add ec53842_526_1_6373 ec53842_526_1_6382) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p ec53842_526_1_6373 ec53842_526_1_6382 Bool.true Bool.true (ec53842_526_1_11098 s p)

private theorem ec53842_526_1_11102 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8716 s b inst

private theorem ec53842_526_1_11104 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8718 s b inst) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8726 s b inst

private theorem ec53842_526_1_11108 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3333377114562068854484305640304) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3333377114562068854484305640304) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3333377114562068854484305640304) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_526_1_3125 d) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) ↦ ec53842_526_1_8721 s b inst

private theorem ec53842_526_1_11109 :
    ∀ (s : Nat) (b : Type) (inst : Fintype b), Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) → @LT.lt Real Real.instLT (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) :=
  fun (s : Nat) (b : Type) (inst : Fintype b) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_11103 s b inst) (ec53842_526_1_6763 s) h

private theorem ec53842_526_1_11110 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) (h : Not (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 3333377114562068854484305640304) ec53842_526_1_3125 (ec53842_526_1_8711 s b inst) (Nat.add ec53842_526_1_6355 ec53842_526_1_6368) (ec53842_526_1_10970 s genericMarker b inst inst_1 hb (ec53842_526_1_10898 s b inst (ec53842_526_1_10748 s genericMarker b inst (ec53842_526_1_8724 s b inst ec53842_526_1_5863 ec53842_526_1_6025 Bool.false Bool.true (ec53842_526_1_11104 s b inst ec53842_526_1_5846 Bool.false (nat_lit 127) (ec53842_526_1_8729 s b inst (ec53842_526_1_11105 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s)) ec53842_526_1_4322 ec53842_526_1_5444 (ec53842_526_1_11108 s b inst ec53842_526_1_2414 (ec53842_526_1_11105 s b inst) (ec53842_526_1_8558 s b inst) (ec53842_526_1_9445 s b inst)) (ec53842_526_1_8734 s b inst (ec53842_526_1_11101 b inst) (ec53842_526_1_6794 s) ec53842_526_1_4379 ec53842_526_1_4285 (ec53842_526_1_11102 s b inst ec53842_526_1_2493 (ec53842_526_1_11101 b inst) (ec53842_526_1_8617 s b inst) (ec53842_526_1_9392 s b inst)) (ec53842_526_1_9509 s b inst)) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec53842_526_1_6569 b inst) (ec53842_526_1_6602 s)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec53842_526_1_6602 s) ec53842_526_1_198 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 50))).1 (ec53842_526_1_11109 s b inst h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec53842_526_1_11103 s b inst) (ec53842_526_1_11107 s b inst) (ec53842_526_1_6938 s b inst)))))) (ec53842_526_1_10261 s b inst inst_1 (ec53842_526_1_11104 s b inst ec53842_526_1_5317 Bool.true (nat_lit 127) (ec53842_526_1_8733 s b inst (ec53842_526_1_6931 s) (ec53842_526_1_11106 s b inst) ec53842_526_1_4233 ec53842_526_1_3961 (ec53842_526_1_11108 s b inst ec53842_526_1_2064 (ec53842_526_1_6931 s) (ec53842_526_1_8297 s b inst) (ec53842_526_1_9508 s b inst)) (ec53842_526_1_11102 s b inst ec53842_526_1_1534 (ec53842_526_1_11106 s b inst) (ec53842_526_1_7861 b inst) (ec53842_526_1_9560 s b inst)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec53842_526_1_6763 s) (ec53842_526_1_11103 s b inst) (ec53842_526_1_11109 s b inst h) ((ec53842_526_1_7078 s).1 (ec53842_526_1_7658 s)))))))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11111 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Classical.byContradiction (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (ec53842_526_1_11110 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11112 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ @Eq.mpr (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s)) (@id (@Eq Prop (ec53842_526_1_6950 s p B b inst (ec53842_526_1_6558 s)) (ec53842_526_1_7037 s b inst (ec53842_526_1_6763 s))) (@ec53842_526_1_117 (ec53842_526_1_6950 s p B b inst) (ec53842_526_1_7037 s b inst) (ec53842_526_1_6558 s) (ec53842_526_1_6763 s) (@ec53842_526_1_178 (ec53842_526_1_6882 s p B b inst) (ec53842_526_1_6981 s b inst) ec53842_526_1_16 (ec53842_526_1_7699 s p B b inst)) (ec53842_526_1_7672 s))) (ec53842_526_1_11111 s genericMarker b inst inst_1 hb)

private theorem ec53842_526_1_11299 :
    ∀ (s : Nat) (p : Nat.Primes) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8987 s p

private theorem ec53842_526_1_11300 :
    ∀ (s : Nat) (p : Nat.Primes) (k : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_526_1_8979 s p) (Nat.mul (Nat.succ n) k) s_1 :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_8993 s p

private theorem ec53842_526_1_11301 :
    ∀ (s : Nat) (p : Nat.Primes), And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_6996 s p) → @LE.le Real Real.instLE (ec53842_526_1_6996 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec53842_526_1_7259 s p) → @LE.le Real Real.instLE (ec53842_526_1_7259 s p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec53842_526_1_6996 s p) (ec53842_526_1_7259 s p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_6996 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec53842_526_1_7259 s p)))))))) :=
  fun (s : Nat) (p : Nat.Primes) ↦ ec53842_526_1_7649 s p

private theorem ec53842_526_1_11302 :
    ∀ (s : Nat) (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → @LT.lt Real Real.instLT (ec53842_526_1_6727 s) (ec53842_526_1_7573 s p) :=
  fun (s : Nat) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec53842_526_1_7573 s p) (ec53842_526_1_6727 s) h

private theorem ec53842_526_1_11303 :
    ∀ (s : Nat) (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_11298 s p) :=
  fun (s : Nat) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6727 s) (ec53842_526_1_11298 s p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6727 s) (ec53842_526_1_6742 s)) (ec53842_526_1_11302 s p h)

private theorem ec53842_526_1_11304 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) → False :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (h : Not (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1204090116336170658072626156) ec53842_526_1_612 (ec53842_526_1_7601 s) (Nat.add ec53842_526_1_3266 ec53842_526_1_5144) (ec53842_526_1_7644 s ec53842_526_1_3266 ec53842_526_1_5144 Bool.true Bool.true (ec53842_526_1_7644 s ec53842_526_1_2179 ec53842_526_1_1367 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec53842_526_1_7632 s) (ec53842_526_1_6694 s) (ec53842_526_1_6523 s) ec53842_526_1_1155 ec53842_526_1_1259 (ec53842_526_1_7637 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)) (ec53842_526_1_8622 s) (ec53842_526_1_355 (ec53842_526_1_6544 s) (ec53842_526_1_140 s) ((ec53842_526_1_6898 s).1 (ec53842_526_1_7479 s genericMarker)) (ec53842_526_1_10356 s p (ec53842_526_1_11099 s p (ec53842_526_1_11299 s p ec53842_526_1_6349 ec53842_526_1_6354 Bool.true Bool.true (ec53842_526_1_11299 s p ec53842_526_1_6255 ec53842_526_1_6292 Bool.true Bool.true (ec53842_526_1_10086 s p (ec53842_526_1_11299 s p ec53842_526_1_5505 ec53842_526_1_5913 Bool.true Bool.false (ec53842_526_1_11300 s p ec53842_526_1_5481 Bool.true (nat_lit 499) (ec53842_526_1_10327 s p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec53842_526_1_6727 s) (ec53842_526_1_11298 s p) (ec53842_526_1_11302 s p h) (ec53842_526_1_6742 s)))) (ec53842_526_1_11300 s p ec53842_526_1_5907 Bool.false (nat_lit 499) (ec53842_526_1_10583 s p ((ec53842_526_1_11301 s p).2.2.2.2.1 (ec53842_526_1_11303 s p h)))))) (ec53842_526_1_10979 s genericMarker p)) (ec53842_526_1_11299 s p ec53842_526_1_6305 ec53842_526_1_6275 Bool.true Bool.true (ec53842_526_1_10292 s genericMarker p (ec53842_526_1_11299 s p ec53842_526_1_6023 ec53842_526_1_5836 Bool.false Bool.true (ec53842_526_1_11300 s p ec53842_526_1_6017 Bool.false (nat_lit 499) (ec53842_526_1_10163 s p (ec53842_526_1_7499 s p ((ec53842_526_1_7279 s p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11297 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_2410 s)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_6948 s p (ec53842_526_1_2410 s)).2.2.2.2.2.2.1 ((ec53842_526_1_6540 s).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_1576 ec53842_526_1_6338))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11298 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11296 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_7259 s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec53842_526_1_11298 s p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec53842_526_1_11301 s p).1 (ec53842_526_1_7677 s p)) (ec53842_526_1_11303 s p h))))) (ec53842_526_1_753 (ec53842_526_1_7220 s) (ec53842_526_1_1374 ec53842_526_1_3343) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6747 s) (nat_lit 0) ec53842_526_1_877 (ec53842_526_1_7339 s) (ec53842_526_1_8174 s) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec53842_526_1_7361 s ec53842_526_1_1298 ec53842_526_1_3343 Bool.false Bool.true (ec53842_526_1_7354 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec53842_526_1_6607 s) (nat_lit 0) ec53842_526_1_1202 (ec53842_526_1_7357 s) (ec53842_526_1_7898 s) (ec53842_526_1_6626 s)) (ec53842_526_1_7361 s ec53842_526_1_865 ec53842_526_1_2657 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec53842_526_1_7277 s) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_563 (nat_lit 0) ec53842_526_1_689 (ec53842_526_1_7357 s) (ec53842_526_1_8362 s) ec53842_526_1_3672) (ec53842_526_1_8964 s)))))))) (ec53842_526_1_10667 s p))) (ec53842_526_1_10996 s genericMarker p))))))) (ec53842_526_1_7655 s ec53842_526_1_1227 Bool.true (nat_lit 301022529084042664240742399) (ec53842_526_1_7651 s OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec53842_526_1_335 (nat_lit 0) ec53842_526_1_798 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec53842_526_1_7632 s)) (ec53842_526_1_8798 s) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec53842_526_1_7644 s ec53842_526_1_2304 ec53842_526_1_4649 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec53842_526_1_7632 s) (ec53842_526_1_6722 s) (ec53842_526_1_6694 s) ec53842_526_1_1379 ec53842_526_1_1122 (ec53842_526_1_7652 s (ec53842_526_1_6523 s) ec53842_526_1_1336 (nat_lit 250) (ec53842_526_1_7637 s ec53842_526_1_246 (ec53842_526_1_6523 s) (ec53842_526_1_6980 s) (ec53842_526_1_8247 s))) (ec53842_526_1_7631 s ec53842_526_1_165 (ec53842_526_1_6694 s) ec53842_526_1_960 (ec53842_526_1_8620 s)) (ec53842_526_1_6963 s)) (ec53842_526_1_7644 s ec53842_526_1_3502 ec53842_526_1_2563 Bool.true Bool.true (ec53842_526_1_7655 s ec53842_526_1_3379 Bool.true (nat_lit 248) (ec53842_526_1_7651 s (ec53842_526_1_6870 s) (ec53842_526_1_6686 s) ec53842_526_1_1540 ec53842_526_1_2202 (ec53842_526_1_7652 s (ec53842_526_1_6726 s) ec53842_526_1_1384 (nat_lit 65536) (ec53842_526_1_7637 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec53842_526_1_7632 s) (ec53842_526_1_6523 s) ec53842_526_1_512 ec53842_526_1_1259 ec53842_526_1_1171 (ec53842_526_1_8622 s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec53842_526_1_7632 s) ec53842_526_1_335 ec53842_526_1_798 (nat_lit 1048576) (ec53842_526_1_8798 s))) (ec53842_526_1_7805 s genericMarker))) (ec53842_526_1_7655 s ec53842_526_1_2297 Bool.true (nat_lit 16318463) (ec53842_526_1_7651 s ec53842_526_1_543 (ec53842_526_1_6726 s) ec53842_526_1_1114 ec53842_526_1_1401 (ec53842_526_1_7652 s ec53842_526_1_335 ec53842_526_1_869 (nat_lit 18446744073709551616) (ec53842_526_1_7637 s (nat_lit 1) ec53842_526_1_335 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1204090116336170658072626156)) (ec53842_526_1_8706 s))) (ec53842_526_1_7631 s ec53842_526_1_448 (ec53842_526_1_6726 s) (ec53842_526_1_7349 s) (ec53842_526_1_7633 s)) (ec53842_526_1_9261 s genericMarker)))))) (@Eq.refl Bool Bool.true)

private theorem ec53842_526_1_11305 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_7590 s p (ec53842_526_1_6727 s) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) ↦ @Classical.byContradiction (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) (ec53842_526_1_11304 s genericMarker p)

private theorem ec53842_526_1_11306 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes) (B : Real), ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B)) :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (B : Real) ↦ @Eq.mpr (ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B))) (ec53842_526_1_7590 s p (ec53842_526_1_6727 s)) (@id (@Eq Prop (ec53842_526_1_7157 s p (OAI.NumberTheory.Transcendence.Mobile.Config.tiny (ec53842_526_1_6534 s p B))) (ec53842_526_1_7590 s p (ec53842_526_1_6727 s))) (@ec53842_526_1_9 (ec53842_526_1_7157 s p) (ec53842_526_1_7590 s p) (@ec53842_526_1_178 (ec53842_526_1_7094 s p) (ec53842_526_1_7573 s p) ec53842_526_1_16 (@ec53842_526_1_104 (ec53842_526_1_6879 s p) (ec53842_526_1_7048 s p) (ec53842_526_1_6530 s p) (ec53842_526_1_7187 s p) (@ec53842_526_1_170 (ec53842_526_1_6770 s p) (ec53842_526_1_6996 s p) ec53842_526_1_634 (@ec53842_526_1_29 (ec53842_526_1_6594 s p) (ec53842_526_1_6833 s p) (@ec53842_526_1_170 (ec53842_526_1_6485 s p) (ec53842_526_1_6764 s p) ec53842_526_1_473 (@ec53842_526_1_80 (ec53842_526_1_6440 s p) (ec53842_526_1_6719 s p) ec53842_526_1_140 (ec53842_526_1_7040 s p))) (ec53842_526_1_2410 s))) (ec53842_526_1_8103 s p))) (ec53842_526_1_6727 s))) (ec53842_526_1_11305 s genericMarker p)

private theorem ec53842_526_1_11424 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) (OAI.NumberTheory.Transcendence.LoopD.hcap s B)) (OAI.NumberTheory.Transcendence.LoopD.bits s B)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (OAI.NumberTheory.Transcendence.MixedTate.Kalman.precision s) B) → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11423 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11306 s genericMarker p B)

private theorem ec53842_526_1_11425 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.alphabet s)) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11424 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11088 s genericMarker p B hB)

private theorem ec53842_526_1_11426 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) (inst : Fintype b), Nonempty b → ec53842_526_1_45 (@Fintype.card b inst) s → @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Nat.cast Real Real.instNatCast (@OAI.NumberTheory.Transcendence.Mobile.Config.D (OAI.NumberTheory.Transcendence.LoopD.cfg s p B) b inst)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) s)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.MixedTate.Kalman.level s p))) (Real.exp (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@Neg.neg Real Real.instNeg (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (OAI.NumberTheory.Transcendence.LoopD.ampFrame s))) → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) (inst : Fintype b) (inst_1 : Nonempty b) (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11425 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11112 s genericMarker p B b inst inst_1 hb)

private theorem ec53842_526_1_11427 :
    ∀ (s : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s → ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) [inst : Fintype b] [Nonempty b], ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst :=
  fun (s : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_526_1_64 ec53842_526_1_6374 s) (p : Nat.Primes) (hp : ec53842_526_1_45 (ec53842_526_1_251 p) s) (B : Real) (hB : ec53842_526_1_16 ec53842_526_1_335 B) (b : Type) [inst : Fintype b] [inst_1 : Nonempty b] (hb : ec53842_526_1_45 (@Fintype.card b inst) s) ↦ ec53842_526_1_11426 s genericMarker p hp B hB b inst inst_1 hb (ec53842_526_1_11416 s genericMarker p B b inst inst_1 hb)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
set_option maxHeartbeats 2000000 in
theorem WorldScales.assemblyStep : WorldScales := by
  unfold WorldScales
  exact (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.enter Nat ec53842_526_1_64 (fun (s : Nat) ↦ ∀ (p : Nat.Primes), ec53842_526_1_45 (ec53842_526_1_251 p) s → ∀ (B : Real), ec53842_526_1_16 ec53842_526_1_335 B → ∀ (b : Type) [inst : Fintype b] [Nonempty b], ec53842_526_1_45 (@Fintype.card b inst) s → @OAI.NumberTheory.Transcendence.LoopD.WorldBounds s p B b inst) ec53842_526_1_6374 ec53842_526_1_11427)

end OAI.NumberTheory.Transcendence.LoopD
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Series
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The local logarithm via a limit of powers

On the open unit disc around 1 the logarithm series equals the limit
of (x^(p^n) - 1) / p^n as n tends to infinity. We prove this directly
by the binomial formula and dominated convergence. This also makes
the homomorphism property transparent.
-/

noncomputable section
namespace PadicComplex

open Topology Filter

namespace LogTheory
variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [NormedField K]
  [NormedAlgebra ℚ_[p] K]
include p

lemma norm_p : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap', Padic.norm_p]

end LogTheory
end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Approximation
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instNontriviallyNormedFieldCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Approaching one by balanced powers

Any nonzero Cp element has a positive power that, rebalanced by a
power of p, lies as close as desired to one. By density and the
ultra inequality, it suffices to treat elements of finite extensions,
where the claim follows from compactness of the shell of norms from
one to p.
-/

namespace PadicComplex
namespace LogTheory

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [NormedField K]

section Compact
variable [NormedAlgebra ℚ_[p] K]

private lemma shell (x : K) (hx : x ≠ 0) :
    ∃ z : ℤ, ‖x * (p : K) ^ z‖ ∈ Set.Icc 1 (p : ℝ) := by
  have h : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  obtain ⟨z, lo, hi⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr hx) h
  refine ⟨z, ?_⟩
  rw [norm_mul, norm_zpow, norm_p, inv_zpow, ← div_eq_mul_inv]
  have : 0 < (p : ℝ) := zero_lt_one.trans h
  have hz : 0 < (p : ℝ)^z := by positivity
  rw [zpow_add₀ this.ne', zpow_one, mul_comm] at hi
  exact ⟨(one_le_div hz).mpr lo, (div_le_iff₀ hz).mpr hi.le⟩

lemma approximation_of_proper [ProperSpace K] : Approximation p K := by
  intro r hr x hx
  choose z hz using fun n : ℕ => shell p (x^n) (pow_ne_zero _ hx)
  let u (n : ℕ) := x ^ n * (p : K) ^ z n
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : K) (p : ℝ)).tendsto_subseq
    (x := u) (fun n => by rw [Metric.mem_closedBall, dist_zero_right]; exact (hz n).2)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq r hr
  have hlt := hφ (Nat.lt_succ_self N)
  refine ⟨_, Nat.sub_pos_of_lt hlt, z (φ (N+1)) - z (φ N), ?_⟩
  have lo : 1 ≤ ‖u (φ N)‖ := (hz _).1
  have hne := norm_pos_iff.mp (zero_lt_one.trans_le lo)
  have hpne : (p : K) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_p]
    have := hp.out.pos
    positivity
  rw [pow_sub₀ x hx hlt.le, ← div_eq_mul_inv, zpow_sub₀ hpne, div_mul_div_comm]
  change ‖u _ / u _ - 1‖ < r
  rw [div_sub_one hne, norm_div, ← dist_eq_norm]
  exact (div_le_self dist_nonneg lo).trans_lt (hN (N+1) (Nat.le_succ _))
end Compact

lemma close_pow [IsUltrametricDist K] {r : ℝ} (hr : r ≤ 1)
    {x : K} (hx : ‖x-1‖ < r) (n : ℕ) : ‖x^n-1‖ < r := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans_lt hx
  | succ n ih => rw [pow_succ]; exact close_mul hr ih hx

open IntermediateField in
lemma approximation_of_algebraic [NormedAlgebra ℚ_[p] K] [Algebra.IsAlgebraic ℚ_[p] K] :
    Approximation p K := by
  intro r hr x hx
  let L := ℚ_[p]⟮x⟯
  let y : L := AdjoinSimple.gen ℚ_[p] x
  have : FiniteDimensional ℚ_[p] L :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have := FiniteDimensional.proper ℚ_[p] L
  have hy : y ≠ 0 := fun h => hx (congrArg L.val h)
  obtain ⟨n, hn, z, hz⟩ := approximation_of_proper p r hr y hy
  refine ⟨n, hn, z, ?_⟩
  change ‖L.val _‖ < r at hz
  rw [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at hz
  exact hz

lemma approximation_cp : Approximation p ℂ_[p] := by
  intro r hr x hx
  let ε := min r 1
  have hpos : 0 < ε := lt_min hr zero_lt_one
  have hle : ε ≤ 1 := min_le_right _ _
  have hx' := norm_pos_iff.mpr hx
  let f := algebraMap (PadicAlgCl p) ℂ_[p]
  have hd : DenseRange f := UniformSpace.Completion.denseRange_coe
  obtain ⟨y, hy⟩ := hd.exists_dist_lt x (mul_pos hpos hx')
  have h1 : ‖f y / x - 1‖ < ε := by
    rwa [div_sub_one hx, norm_div, div_lt_iff₀ hx', ← dist_eq_norm, dist_comm]
  have hfy : f y ≠ 0 := (div_ne_zero_iff.mp (close_ne (h1.trans_le hle))).1
  obtain ⟨n, hn, z, hz⟩ := approximation_of_algebraic p ε hpos y
    (fun h => hfy (by rw [h, map_zero]))
  have h2 : ‖f y ^ n * (p : ℂ_[p]) ^ z - 1‖ < ε := by
    have : ‖f (y ^ n * (p : PadicAlgCl p) ^ z - 1)‖ < ε := by
      change ‖((_ : PadicAlgCl p) : ℂ_[p])‖ < ε
      rwa [norm_extends]
    rwa [map_sub, map_mul, map_pow, map_zpow₀, map_natCast, map_one] at this
  have h := close_mul hle (close_pow hle (close_inv hle h1) n) h2
  rw [inv_div, ← mul_assoc, ← mul_pow, div_mul_cancel₀ _ hfy] at h
  exact ⟨n, hn, z, h.trans_le (min_le_left ..)⟩

end LogTheory

/-- After a positive power and multiplication by an integral power of p,
a nonzero Cp element is as close to 1 as desired. -/
lemma exists_power_close {p : ℕ} [Fact p.Prime]
    {x : ℂ_[p]} (hx : x ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, ‖x ^ n * (p : ℂ_[p]) ^ z - 1‖ < r :=
  LogTheory.approximation_cp p r hr x hx

end PadicComplex
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Existence and uniqueness of the logarithm

The local logarithm extends by Baer's criterion; uniqueness in Cp
uses approximation by balanced powers.
-/

noncomputable section
namespace PadicComplex
open LogTheory

variable {K : Type*} [NormedField K]

namespace IsLog

variable {p : ℕ} {f : K → K} (hf : IsLog p f)
include hf

lemma one : f 1 = 0 := by
  simpa using (hf.mul (one_ne_zero : (1 : K) ≠ 0) one_ne_zero)

lemma pow (x : K) (n : ℕ) : f (x^n) = n * f x := by
  induction n with
  | zero => simp [hf.one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx, hf.at_zero]
    rw [pow_succ, hf.mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma inv (x : K) : f x⁻¹ = -f x := by
  by_cases hx : x = 0
  · simp [hx, hf.at_zero]
  rw [eq_neg_iff_add_eq_zero, ← hf.mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, hf.one]

lemma zpow (x : K) (z : ℤ) : f (x^z) = z * f x := by
  cases z using Int.rec with
  | ofNat n => simp [hf.pow]
  | negSucc n => simp [hf.inv, hf.pow] <;> ring

variable [hp : Fact p.Prime] [CharZero K]

lemma balanced {x : K} (hx : x ≠ 0) (n : ℕ) (z : ℤ) :
    f (x ^ n * (p : K) ^ z) = n * f x := by
  have hpne : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [hf.mul (pow_ne_zero _ hx) (zpow_ne_zero _ hpne), hf.pow, hf.zpow, hf.at_p, mul_zero, add_zero]

end IsLog

variable {p : ℕ} [Fact p.Prime]

lemma log_one : log (1 : ℂ_[p]) = 0 := (isLog p).one

lemma log_mul {x y : ℂ_[p]} (hx : x ≠ 0) (hy : y ≠ 0) : log (x*y) = log x + log y :=
  (isLog p).mul hx hy

lemma log_zpow (x : ℂ_[p]) (z : ℤ) : log (x^z) = z * log x := (isLog p).zpow x z

end PadicComplex

open PadicComplex PadicComplex.LogTheory
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Log_Exp
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instNormedAlgebraClosureAtCompletedAt _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exponential and logarithm

We verify the exponential series' exact convergence disc
(Cp, and normed extensions of Qp), and prove norm estimates
and the inverse relationship between exponential and logarithm.
-/

noncomputable section

namespace PadicComplex

open Filter NormedSpace Topology

variable (p : ℕ) [hp : Fact p.Prime]

include hp in
private lemma p_real : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt

lemma expRadius_pos : 0 < expRadius p :=
  Real.rpow_pos_of_pos (zero_lt_one.trans (p_real p)) _

lemma expRadius_lt_one : expRadius p < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (p_real p)
    (div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr (p_real p)))

lemma expRadius_pow : expRadius p ^ (p-1) = (p : ℝ)⁻¹ := by
  rw [expRadius, ← Real.rpow_mul_natCast (by positivity), Nat.cast_sub hp.out.one_le,
    Nat.cast_one, div_mul_cancel₀ _ (sub_pos.mpr (p_real p)).ne', Real.rpow_neg_one]

lemma inv_p_le_expRadius : (p : ℝ)⁻¹ ≤ expRadius p := by
  rw [← expRadius_pow]
  exact pow_le_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.sub_pos_of_lt hp.out.one_lt).ne'

namespace LogTheory
variable (K : Type*) [NormedField K] [NormedAlgebra ℚ_[p] K]

private lemma norm_factorial (n : ℕ) :
    ‖(n.factorial : K)‖ = expRadius p ^ ((p-1) * padicValNat p n.factorial) := by
  rw [norm_natCast p K n.factorial_pos, pow_mul, expRadius_pow, inv_pow]

lemma le_norm_factorial (n : ℕ) :
    expRadius p ^ (n-1) ≤ ‖(n.factorial : K)‖ := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [norm_factorial p]
  exact pow_le_pow_of_le_one (expRadius_pos p).le (expRadius_lt_one p).le
    (Nat.le_sub_one_of_lt (sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn))

variable {p K}

variable [CompleteSpace K]

variable [IsUltrametricDist K]

section
omit [CompleteSpace K] [NormedAlgebra ℚ_[p] K]

lemma norm_hasSum_le {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

omit [IsUltrametricDist K] in
private lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

private lemma norm_of_quadratic {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (expRadius_pos p), sq]
  gcongr
end

section
omit [CompleteSpace K]
variable {f : K → K}

lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr (hf.series (hx.trans (expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (expRadius_pos p).le) fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

end

end LogTheory

variable {p}

lemma norm_log {x : ℂ_[p]} (hx : ‖x-1‖ < expRadius p) : ‖log x‖ = ‖x-1‖ :=
  LogTheory.norm_log (isLog p) hx

end PadicComplex
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Consequences_Reduction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Reduction of independence to the local setting

Given linearly independent logarithms, change scale by positive
integers so the local quantitative estimate applies (also the
starting point for our measure bound). In particular this gives
nonvanishing; return to the original scale. This proves the first
assertion of `thm:main`.
-/

noncomputable section
namespace PadicComplex

lemma log_prod {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {x : ι → ℂ_[p]} (hne : ∀ i ∈ s, x i ≠ 0) :
    log (∏ i ∈ s, x i) = ∑ i ∈ s, log (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [log_one]
  | @insert i s hi IH =>
    rw [Finset.forall_mem_insert] at hne
    rw [Finset.prod_insert hi, Finset.sum_insert hi, log_mul hne.1
      (Finset.prod_ne_zero_iff.mpr hne.2), IH hne.2]

end PadicComplex

namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial

section
variable {p : ℕ} [hp : Fact p.Prime]

/-- The local quantitative estimate applies after rescaling, for any finite
linearly independent list of algebraic logarithms. -/
theorem rescale_bound (h : LocalLaw) {s : ℕ} (hs : 0 < s)
    (a : Fin s → ℂ_[p]) (hne : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (hli : LinearIndependent ℚ (log ∘ a)) :
    ∃ m : Fin s → ℕ, (∀ i, 0 < m i) ∧
      ∀ d : ℕ, ∃ C > (0 : ℝ), ∀ H : ℝ, 2 ≤ H → ∀ A : MvPolynomial (Fin s) ℤ,
        A ≠ 0 → A.totalDegree ≤ d → (∀ k, ‖A.coeff k‖ ≤ H) →
        H ^ (-C) ≤ ‖aeval (fun i => (m i : ℂ_[p]) * log (a i)) A‖ := by
  have hp' := hp.out.pos
  have hr : 0 < ((p : ℝ)^4)⁻¹ := by positivity
  choose m hm z hz using fun i => exists_power_close (hne i) hr
  let b (i : Fin s) := a i ^ m i * (p : ℂ_[p]) ^ z i
  have bne (i) : b i ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (hne i)) (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp'.ne'))
  have bl (i) : log (b i) = m i * log (a i) :=
    (isLog p).balanced (hne i) (m i) (z i)
  have balg (i) : IsAlgebraic ℚ (b i) :=
    mem_algebraicClosure_iff.mp (mul_mem
      (pow_mem (mem_algebraicClosure_iff.mpr (halg i)) _) (zpow_mem (natCast_mem _ _) _))
  have bindep (n : Fin s → ℤ) (hn : ∏ i, b i ^ n i = 1) : n = 0 := by
    have hen := congrArg log hn
    rw [log_prod (fun i _ => zpow_ne_zero (n i) (bne i)), log_one] at hen
    funext i
    have hi := Fintype.linearIndependent_iff.mp hli (fun i => (n i : ℚ) * m i)
    have hne' : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    refine Int.cast_eq_zero.mp ((mul_eq_zero.mp (hi ?_ i)).resolve_right hne')
    simpa [log_zpow, bl, Algebra.smul_def, mul_assoc] using hen
  refine ⟨m, hm, fun d => ?_⟩
  obtain ⟨C, Cpos, hC⟩ := h p s hs b balg hz bindep (max 2 d) (le_max_left ..)
  rw [← show log ∘ b = _ from funext bl]
  exact ⟨C, Cpos, fun H hH A hA hd => hC H hH A hA (hd.trans (le_max_right ..))⟩

end

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Consequences_Measure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.instNonemptyCarry _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Diophantine measures for logarithms

The `LocalLaw` input gives even power-law bounds for small-disc logarithms
of multiplicatively independent elements. By rescaling, the same holds on
any linearly independent family of logarithms. We deduce finite Diophantine
type on **all** logarithms of algebraic numbers.

This implies the weaker headline integer measure and its version with
algebraic coefficients. As in the latter's norm argument, this uses
arithmetic transfer (here shared with other papers).
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicLogarithms
open PadicComplex MvPolynomial Arith

section FiniteType

variable {p : ℕ} [hp : Fact p.Prime]

/-- A nonzero algebraic-number logarithm to avoid empty/dimension-zero edge cases
in applying the local law. -/
lemma exists_nonzero_log (p : ℕ) [hp : Fact p.Prime] :
    ∃ z ∈ logs p, z ≠ 0 := by
  let n := 1 + p^2
  have hn : ‖(n : ℂ_[p])-1‖ = ((p : ℝ)⁻¹)^2 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_sub_cancel_left, norm_pow]
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have h : ‖(n : ℂ_[p])-1‖ < expRadius p := by
    rw [hn]
    apply lt_of_lt_of_le _ (inv_p_le_expRadius _)
    rw [sq]
    exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨_, ⟨n, Nat.cast_ne_zero.mpr (by unfold n; omega), ?_, rfl⟩, ?_⟩
  · exact mem_algebraicClosure_iff.mp (natCast_mem _ _)
  · rw [← norm_pos_iff, norm_log h, hn]
    positivity

theorem LogsFiniteType.assemblyStep : LocalLaw → FiniteTransfer → LogsFiniteType := by
  intro h ft p hp ι _ x hx
  obtain ⟨z,hz,hne⟩ := exists_nonzero_log p
  let S := insert z (Set.range x)
  obtain ⟨b,hb,hspan,hlin⟩ := exists_linearIndependent ℚ S
  have := ((Set.finite_range x).insert z |>.subset hb).fintype
  have hbne : b.Nonempty := by
    by_contra! he
    have : z ∈ Submodule.span ℚ b := hspan.symm ▸ Submodule.subset_span (Set.mem_insert _ _)
    simp [he, hne] at this
  have := hbne.coe_sort
  let e := (Fintype.equivFin b).symm
  have he (i) : (e i).val ∈ logs p := Set.insert_subset hz (Set.range_subset_iff.mpr hx) (hb (e i).property)
  choose a ane aalg ha using he
  have hi : LinearIndependent ℚ (log ∘ a) := by
    rw [show log ∘ a = _ from funext ha]
    exact hlin.comp _ e.injective
  obtain ⟨m,hm,hbound⟩ := rescale_bound h Fintype.card_pos a ane aalg hi
  let y i := (m i : ℂ_[p]) * log (a i)
  have hy : HasFiniteMeasure y := by
    apply (hasFiniteMeasure_iff_int _).mpr
    intro d
    obtain ⟨C,hC,hbnd⟩ := hbound d
    exact ⟨C,hC, fun H hH f hd hc hv =>
      hbnd H hH f (fun h => hv (by rw [h,map_zero])) hd hc⟩
  let K := IntermediateField.adjoin ℚ (Set.range y)
  have heb (i) : (e i).val ∈ K := by
    have hm' : (m i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    rw [← ha, ← inv_mul_cancel_left₀ hm' (log (a i))]
    exact K.mul_mem (K.inv_mem (natCast_mem K _))
      (IntermediateField.subset_adjoin ℚ (Set.range y) (Set.mem_range_self i))
  have hsub : Submodule.span ℚ S ≤ K.toSubalgebra.toSubmodule := by
    rw [← hspan, Submodule.span_le]
    intro t ht
    simpa using heb (e.symm ⟨t, ht⟩)
  exact hy.fdt_adjoin _ _ (fun i => hsub (Submodule.subset_span (Set.mem_insert_of_mem _
    (Set.mem_range_self i))))

end FiniteType

open Filter in
private lemma weaken (C : ℝ) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → 2 ≤ H ∧
      ∀ r : ℝ, H ^ (-C) ≤ r → -Real.logb 2 r ≤ (2 : ℝ) ^ (Real.logb 2 H ^ (1 : ℝ)) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 2, (Real.isLittleO_log_id_atTop.const_mul_left
    (C / Real.log 2)).bound zero_lt_one] with H hH hlog
  refine ⟨hH, fun r hr => ?_⟩
  have hH0 : 0 < H := by linarith
  rw [Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hH0]
  apply le_trans (neg_le_neg (Real.logb_le_logb_of_le (by norm_num) (by positivity) hr))
  rw [Real.logb, Real.log_rpow hH0, neg_mul, neg_div, neg_neg, ← div_mul_eq_mul_div]
  rw [id_eq, Real.norm_of_nonneg hH0.le, one_mul] at hlog
  exact (le_abs_self _).trans hlog

theorem MeasureBound.assemblyStep :
    LogsFiniteType → Independence → FiniteTransfer → MeasureBound := by
  intro h hi ft p hp ι _ a ane aalg hlin k _
  have hm := h p _ (log ∘ a) (fun i => ⟨_, ane i, aalg i, rfl⟩)
  obtain ⟨C,_,hb⟩ := ((hasFiniteMeasure_iff_int _).mp hm) k
  obtain ⟨H₀,h₀⟩ := weaken C
  refine ⟨1,zero_lt_one,H₀, fun H hH A hne hd hc => ?_⟩
  have hai : AlgebraicIndependent ℤ (log ∘ a) :=
    (hi p _ a ane aalg hlin).restrictScalars (FaithfulSMul.algebraMap_injective _ _)
  have hv := mt (algebraicIndependent_iff.mp hai A) hne
  exact ⟨hv, (h₀ H hH).2 _ (hb H (h₀ H hH).1 A hd hc hv)⟩

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_Theorems
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic independence and regulators of p-adic logarithms -/

section

theorem OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled :
    OAI.NumberTheory.Transcendence.LoopD.WorldScales :=
  @OAI.NumberTheory.Transcendence.LoopD.WorldScales.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assemblyStep

theorem OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled :
    OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw :=
  @OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ReachLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Spec.assembled)
    (@OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldLaw.assembled)
    (@OAI.NumberTheory.Transcendence.LoopD.WorldScales.assembled)
    (@OAI.NumberTheory.Transcendence.MixedTate.Kalman.ControlLaw.assembled)

theorem OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled :
    OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LocalLaw.assembled)
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_PadicLogarithms_AlgebraicIndependence
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Algebraic independence of p-adic logarithms -/

section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open PadicComplex MvPolynomial NumberField

attribute [local instance 2000] Valued.completable

theorem logarithmMeasure_oai :
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Finite ι] (a : ι → ℂ_[p]),
    (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) → LinearIndependent ℚ (log ∘ a) →
    ∀ k : ℕ, 2 ≤ k → ∃ C > (0 : ℝ), ∃ H₀ : ℝ, ∀ H : ℝ, H₀ ≤ H →
      ∀ A : MvPolynomial ι ℤ, A ≠ 0 → A.totalDegree ≤ k → (∀ m, ‖AddMonoidAlgebra.coeff A m‖ ≤ H) →
        aeval (log ∘ a) A ≠ 0 ∧
        -Real.logb 2 ‖aeval (log ∘ a) A‖ ≤ (2 : ℝ) ^ (Real.logb 2 H ^ C) :=
  @OAI.NumberTheory.Transcendence.PadicLogarithms.MeasureBound.assemblyStep
    (@OAI.NumberTheory.Transcendence.PadicLogarithms.LogsFiniteType.assembled)
    @algebraicIndependent_logarithms
    (@OAI.NumberTheory.Transcendence.Arith.FiniteTransfer.assembled)

attribute [local instance 2000] AddCommGroup.toAddCommMonoid

end OAI.NumberTheory.Transcendence.PadicLogarithms
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure_oai := @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmMeasure_oai
