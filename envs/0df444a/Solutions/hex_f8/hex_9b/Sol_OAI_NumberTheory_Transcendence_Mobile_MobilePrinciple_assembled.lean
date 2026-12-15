-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T14:47:21.17752+00:00
-- url     : https://prove2.me/submissions/f7107c57-ce98-481a-afbe-055a89e81387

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
import Definitions.hex_9b.hex_0b.Def_OAIQ840LP009
import Definitions.hex_d5.hex_7e.Def_OAIQ840LP012
import Definitions.hex_7d.hex_43.Def_OAIQ840LP014
import Theorems.hex_37.hex_67.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe
import Theorems.hex_04.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLt
import Theorems.hex_2c.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_add
import Theorems.hex_70.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_dist
import Theorems.hex_95.hex_f0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_join
import Theorems.hex_bc.hex_78.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_left
import Theorems.hex_92.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_merge
import Theorems.hex_67.hex_d9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Monomial_Proof_right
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
import Theorems.hex_4c.hex_a2.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe
import Theorems.hex_76.hex_22.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe
import Theorems.hex_05.hex_5e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe
import Theorems.hex_39.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken
import Theorems.hex_aa.hex_6f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2
import Theorems.hex_94.hex_cc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower
import Theorems.hex_dd.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left
import Theorems.hex_72.hex_64.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift
import Theorems.hex_57.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear
import Theorems.hex_ef.hex_57.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat
import Theorems.hex_fc.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_right
import Theorems.hex_ce.hex_47.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule
import Theorems.hex_1b.hex_29.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe
import Theorems.hex_2e.hex_f1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLt
import Theorems.hex_9d.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false
import Theorems.hex_10.hex_80.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule
import Theorems.hex_21.hex_b4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules
import Theorems.hex_73.hex_f9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false
import Theorems.hex_a9.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules
import Theorems.hex_29.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules
import Theorems.hex_b2.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_neg_rule
import Theorems.hex_f9.hex_06.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit
import Theorems.hex_7f.hex_cf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule
import Theorems.hex_43.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven
import Theorems.hex_83.hex_be.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules
import Theorems.hex_85.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW
import Theorems.hex_28.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS
import Theorems.hex_7d.hex_26.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW
import Theorems.hex_7c.hex_c5.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe
import Theorems.hex_6f.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt
import Theorems.hex_e4.hex_c8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe
import Theorems.hex_5e.hex_8c.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_mono
import Theorems.hex_aa.hex_61.Thm_OAI_NumberTheory_Transcendence_MatrixApprox_Near_refl
import Theorems.hex_e4.hex_70.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Approx_symm
import Theorems.hex_7f.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_Machine_Small_opBound
import Theorems.hex_15.hex_df.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_chips_fit
import Theorems.hex_25.hex_0f.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ellScale
import Theorems.hex_aa.hex_f3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ell_le_cap
import Theorems.hex_f2.hex_a3.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_gas_le
import Theorems.hex_8b.hex_76.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_ideal_obstruction
import Theorems.hex_26.hex_af.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_large
import Theorems.hex_42.hex_2e.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_lost_on_collapse
import Theorems.hex_a9.hex_1c.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_quota_pos
import Theorems.hex_66.hex_2d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_s_le_ell
import Theorems.hex_ad.hex_1d.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_setup_valid
import Theorems.hex_27.hex_50.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_toll_to_quota
import Theorems.hex_66.hex_f4.Thm_OAI_NumberTheory_Transcendence_Tensor_Sensor_SensorPrinciple_assembled

section
-- module Solutions.OAIQ840LP.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

theorem L_neg (b : Bool) (x : ℝ) : L b (-x) = L b x := by rw [L_eq, L_eq, Real.log_neg_eq_log]

local prefix:75 "-ₗ " => RealTerm.neg

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem inv (x : ℝ) (s : Bool) (n d : Nat) (h : Scale x 1 s n d) :
    Scale x⁻¹ 1 s d n := by
  unfold Scale at *
  rw [h]
  cases s <;> simp [sgn]

theorem Kinv (b : Bool) (d : Nat) :
    K b 1 d = -ₗ (K b d 1) := by simp [K, L_eq, RealTerm.neg, neg_div]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Actions
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Actions on rows, path expansions

The two criteria compose: good behavior reads evaluation rows across
a chain of gates; terminal behavior uses products of kernels.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix Kronecker

variable {S B U V T : Type}

/-! ## Moves and play -/

namespace Plays
variable {R : Type} [Semiring R] [Fintype V]
variable {A : Matrix (S × V) (S × U) R}
  {i j : S} {x : V → R} {y : U → R}

theorem coeff [DecidableEq S] (h : Plays A i x j y) (k : S) (u : U) :
    ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0 := by
  by_cases e : j = k <;> simpa only [e, ite_true, if_true, ite_false, if_false] using h k u

end Plays

/-! ## Monomial exponents -/

/-! ## Common kernels

For a family of expansions (e.g., one in each block of a block diagonal
matrix), we may need a *common* set of kernel polynomials. We package
these separately from the sector witnesses.
-/

/-! ## Kernel chains -/

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_ZariskiCurve
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Affine Zariski closure and polynomial specialization

Includes a modified port of `OAI/LinearAlgebra/SpectralBooks/ZariskiCurve.lean` from
OpenAI's November release under Apache License 2.0 (see LICENSE). Changes include module mode,
namespace and naming conventions. We also record the definitional equality with Mathlib's
zero locus of the vanishing ideal, and add lemmas to show membership using interpolation.

For affine algebraic sets with complex coordinates and fields of definition inside ℂ, there
is also the separate Groups Preaffine API. Here we need general fields (including p-adics)
but only a few elementary lemmas.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-! ## Port from ZariskiCurve -/

variable {K ι : Type*} [Field K]

theorem subset_zcl (S : Set (ι → K)) : S ⊆ zcl S :=
  fun x hx _ hp ↦ hp x hx

@[simp] theorem zcl_idem (S : Set (ι → K)) :
    zcl (zcl S) = zcl S :=
  Set.Subset.antisymm (fun _ hx p hp ↦ hx p fun _ hy ↦ hy p hp)
    (subset_zcl _)

/-! ## Additional lemmas -/
open MvPolynomial

@[simp] theorem zcl_univ : zcl (Set.univ : Set (ι → K)) = Set.univ :=
  Set.univ_subset_iff.mp (subset_zcl _)

theorem isClosed_zcl [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] (S : Set (ι → K)) :
    IsClosed (zcl S) := by
  simp only [zcl, Set.ofPred_forall]
  exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
    isClosed_singleton.preimage (continuous_eval p)

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Tensor_Sensor_Game
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Single-gate arithmetic sensor interface

Finite, explicit, game-like variant of P1 §S. A game consists of a `defeated`
predicate on gates (of arbitrary finite sizes) satisfying some closure rules.
The sensor principle is the existence of such a predicate capturing cheap cell sums
yet incompatible with approximating a target.

This formulation avoids global recursion and any need to enumerate all branches or
manage angular limits. A game handles data at every place. Transfer can be invoked
on the fly; stop gauges are just another free move.

* The gate coefficients range over characteristic-zero fields.
* `defeated t r M`: think of `t ∈ [0,1]` as transfer budget **already spent**,
  and `r` an absolute rank tolerance. Larger `t, r` make this a stronger proposition.
* `step` is the paid move; to defeat an algebraic gate it suffices to come close
  (at enough embeddings, possibly to different precisions) to gates at those places
  known defeated.
* Heights and precisions use **natural logs**.
* Sizes of raw ports, norms of gauges, number of possible continuations and algebraic degrees
  don't enter the cost.

There is deliberately no rule about individual prices, asymptotic ensembles or powers.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Sensor

open MatrixApprox Arith Arith.Emb

namespace Game
variable {L cost L' cost' : ℝ} (G : Game L cost) {p q : Ports} {t t' r r' d : ℝ}

variable {K K' : Type} [Field K] [CharZero K] [Field K'] [CharZero K'] {M X : Gate p K}

theorem isClosed_defeated [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsClosed {M : Gate p K | G.defeated t r M} := by
  have hc : Continuous (Gate.asFn : Gate p K → _) :=
    continuous_pi fun _ => continuous_id.matrix_elem _ _
  convert (isClosed_zcl (Gate.asFn '' {M : Gate p K | G.defeated t r M})).preimage hc
  ext M
  exact ⟨fun h => subset_zcl _ ⟨M,h,rfl⟩, G.of_mem_zcl⟩

section
variable {G}

theorem defeated.mono (h : G.defeated t' r' M) (ht : t ≤ t') (hr : r ≤ r') :
    G.defeated t r M :=
  G.mono ht hr h

theorem defeated.restrict (h : G.defeated t r M) (g : Restr p q K) :
    G.defeated t r (g.act M) :=
  G.restrict g h

theorem defeated.add_rank (h : G.defeated t r' M) (hx : LowRank d X) (hr : r + d ≤ r') :
    G.defeated t r (M + X) :=
  G.add_rank (h.mono le_rfl hr) hx

/-- Absorb a low-rank error into the defeated gate. -/
theorem defeated.near {F : Type} [NormedField F] [CharZero F] {a : ℝ}
    {A B : Gate p F} (h : G.defeated t r' B) (he : Near d a A B) (hr : r + d ≤ r') :
    ∃ C : Gate p F, G.defeated t r C ∧ MatSmall a (A - C) := by
  rcases he with ⟨Y,hY,hS⟩
  exact ⟨_, h.add_rank hY hr, by rwa [← sub_sub]⟩

end

open MvPolynomial

end Game

end OAI.NumberTheory.Transcendence.Tensor.Sensor
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Spec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiler interface

A version of the polynomial good and terminal operations, for the
single-gate version of the sensor principle. Criteria involve ordinary
finite samples: separation is measured by an interpolation bound;
packing by a plane covering bound. No regularity assumption on the
samples (in particular, no terminal packing grids) is needed.

Use `Strategy` like a `Game`; it suffices that terminal and good
witnesses appear in any state/memory dimensions. To absorb low-rank
corrections: see `Game.defeated.near`. Terminal witnesses themselves
allow no error; to pay for tiny perturbations one may of course
propagate them back to the stopping node that charges precision.

Additional API for `Game`, with transparent `lost` (input is just a
matrix; ports inferred).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MatrixApprox
open Tensor.Sensor
open scoped Kronecker

namespace Tensor.Sensor.Game

variable {l cost t r : ℝ} {G : Game l cost}
  {A W C B A' W' C' B' : Type}
  [Fintype A] [Fintype W] [Fintype C] [Fintype B]
  [Fintype A'] [Fintype W'] [Fintype C'] [Fintype B']
  {K : Type} [Field K] [CharZero K]
  {M : Matrix (C × B) (A × W) K}

namespace lost

theorem transform (h : G.lost t r M)
    (c : Matrix C' C K) (b : Matrix B' B K)
    (a : Matrix A A' K) (w : Matrix W W' K) :
    G.lost t r ((c ⊗ₖ b) * M * (a ⊗ₖ w)) :=
  defeated.restrict (q := ⟨A',W',C',B'⟩) h ⟨a,w,c,b⟩

theorem submatrix (h : G.lost t r M)
    (c : C' → C) (b : B' → B) (a : A' → A) (w : W' → W) :
    G.lost t r (M.submatrix (Prod.map c b) (Prod.map a w)) := by
  classical
  convert transform h
    (Matrix.of fun i j => if c i = j then 1 else 0)
    (Matrix.of fun i j => if b i = j then 1 else 0)
    (Matrix.of fun i j => if a j = i then 1 else 0)
    (Matrix.of fun i j => if w j = i then 1 else 0) using 1
  all_goals try with_reducible_and_instances rfl
  ext
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Prod.map, mul_ite, ite_mul]

theorem mono (h : G.lost t r M) {t' r' : ℝ} (ht : t' ≤ t) (hr : r' ≤ r) :
    G.lost t' r' M :=
  defeated.mono h ht hr

theorem add_rank (h : G.lost t r M) {r' d : ℝ} {X : Matrix (C × B) (A × W) K}
    (hx : LowRank d X) (hr : r' + d ≤ r) :
    G.lost t r' (M + X) :=
  defeated.add_rank h hx hr

theorem near {F : Type} [NormedField F] [CharZero F] {d a r' : ℝ}
    {X Y : Matrix (C × B) (A × W) F}
    (h : G.lost t r Y) (he : Near d a X Y) (hr : r' + d ≤ r) :
    ∃ Z, G.lost t r' Z ∧ MatSmall a (X - Z) :=
  defeated.near h he hr

end lost
end Tensor.Sensor.Game

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary matrix-approximation lemmas

See `Near.mul` for a product rule that only needs norm bounds on
one side of both approximations, e.g., `A` and `B` but not `A'` or `B'`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

variable {m n p q ι K : Type*} {r s a b : ℝ} {A A' B B' : Matrix m n K}

section rank

variable [Field K] [Fintype n]

theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  unfold rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

namespace LowRank

theorem nonneg (h : LowRank r A) : 0 ≤ r := le_trans (Nat.cast_nonneg _) h

theorem zero : LowRank 0 (0 : Matrix m n K) := by simp [LowRank]

theorem width (A : Matrix m n K) : LowRank (Fintype.card n) A :=
  Nat.cast_le.mpr A.rank_le_card_width

theorem add (h : LowRank r A) (h' : LowRank s B) : LowRank (r+s) (A+B) := by
  have H := (Nat.cast_le (α:=ℝ)).mpr (rank_add_le A B)
  rw [Nat.cast_add] at H
  exact H.trans (add_le_add h h')

theorem mul_right [Fintype p] (h : LowRank r A) (B : Matrix n p K) : LowRank r (A * B) :=
  (Nat.cast_le.mpr (A.rank_mul_le_left B)).trans h

theorem mul_left [Fintype m] (h : LowRank r A) (B : Matrix p m K) : LowRank r (B * A) :=
  (Nat.cast_le.mpr (B.rank_mul_le_right A)).trans h

theorem smul (h : LowRank r A) (c : K) : LowRank r (c • A) := by
  classical
  simpa only [Matrix.mul_smul, Matrix.mul_one] using
    h.mul_right (c • (1 : Matrix n n K))

theorem neg (h : LowRank r A) : LowRank r (-A) := by simpa using h.smul (-1)

theorem transpose [Fintype m] (h : LowRank r A) : LowRank r Aᵀ := by
  simpa only [LowRank, rank_transpose] using h

theorem mul_sub_mul [Fintype p] {B B' : Matrix n p K}
    (h : LowRank r (A-A')) (h' : LowRank s (B-B')) :
    LowRank (r+s) (A*B - A'*B') := by
  simpa only [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] using
    (h.mul_right B).add (h'.mul_left A')

end LowRank
end rank

section small

variable [NormedField K]

namespace MatSmall

theorem mono (h : MatSmall a A) (hab : a ≤ b) : MatSmall b A :=
  fun i j => (h i j).trans (Real.exp_le_exp.mpr hab)

theorem zero : MatSmall a (0 : Matrix m n K) := by
  intro i j; simpa using (Real.exp_pos a).le

theorem neg (h : MatSmall a A) : MatSmall a (-A) := by
  intro i j; simpa using h i j

theorem add (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A+B) :=
  fun i j => norm_add_le_exp (h i j) (h' i j)

theorem sub (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (max a b + 1) (A-B) := by rw [sub_eq_add_neg]; exact h.add h'.neg

theorem mul [Fintype n] {B : Matrix n p K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a+b + log (Fintype.card n)) (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact norm_sum_le_exp (fun k => norm_mul_le_exp (h i k) (h' k j))

theorem one [DecidableEq m] : MatSmall 0 (1 : Matrix m m K) := by
  intro i j; rw [one_apply]; split <;> simp

end MatSmall
end small

section near

variable [NormedField K] [Fintype n]

theorem MatSmall.near (h : MatSmall a (A-B)) : Near 0 a A B :=
  ⟨0, LowRank.zero, by simpa⟩

namespace Near

@[symm]
theorem symm (h : Near r a A B) : Near r a B A := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨-X, hX.neg, by rw [show B-A - -X = -(A-B-X) by abel]; exact e.neg⟩

theorem of_corrected {C : Matrix m n K} (e : MatSmall a (A-C)) (h : LowRank r (C-B)) :
    Near r a A B := ⟨_, h, by simpa⟩

/-- Correct the right matrix by low rank. -/
theorem corrected (h : Near r a A B) :
    ∃ C, MatSmall a (A-C) ∧ LowRank r (C-B) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨B+X, by rwa [← sub_sub], by simpa⟩

theorem trans (h : Near r a A B) (h' : Near s b B B') :
    Near (r+s) (max a b + 1) A B' := by
  obtain ⟨X, hX, e⟩ := h
  obtain ⟨Y, hY, f⟩ := h'
  refine ⟨_, hX.add hY, ?_⟩
  rw [show A-B'-(X+Y) = (A-B-X)+(B-B'-Y) by abel]
  exact e.add f

theorem submatrix [Fintype q] (h : Near r a A A') (f : p → m) (g : q → n) :
    Near r a (A.submatrix f g) (A'.submatrix f g) := by
  obtain ⟨X, hX, e⟩ := h
  exact ⟨_, hX.submatrix f g, e.submatrix f g⟩

variable [Fintype p] {B B' : Matrix n p K} {e f : ℝ}

theorem error_arithmetic (a b e f d : ℝ) :
    max (e+b+d) (max a e + 1 + f + d) + 1 ≤
      max (e+b) (max (a+f) (e+f)) + d + 2 := by
  rw [max_add_add_right a e f]
  rw [← max_add_add_right _ _ 1]
  exact max_le (by linarith [le_max_left (e+b) (max a e + f)])
    (by linarith [le_max_right (e+b) (max a e + f)])

/-- Product rule using size bounds on the left matrices only. -/
theorem mul (h : Near r e A A') (h' : Near s f B B')
    (hA : MatSmall a A) (hB : MatSmall b B) :
    Near (r+s) (max (e+b) (max (a+f) (e+f)) + log (Fintype.card n) + 2) (A*B) (A'*B') := by
  obtain ⟨C, hC, rC⟩ := h.corrected
  obtain ⟨D, hD, rD⟩ := h'.corrected
  refine of_corrected ?_ (rC.mul_sub_mul rD)
  have hCs : MatSmall (max a e + 1) C := by simpa using hA.sub hC
  have hsum := (hC.mul hB).add (hCs.mul hD)
  rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel] at hsum
  exact hsum.mono (error_arithmetic ..)

/-- Product rule for precisions expressed as a common number of nats
relative to neither matrix itself but chosen upper size bounds. -/
theorem mul_precision {c : ℝ} (h : Near r (a-c) A A') (h' : Near s (b-c) B B')
    (hA : MatSmall a A) (hB : MatSmall b B) (hc : 0 ≤ c) :
    Near (r+s) (a+b + log (Fintype.card n) + 2 - c) (A*B) (A'*B') := by
  refine (h.mul h' hA hB).mono le_rfl ?_
  rw [max_eq_left (show a-c+(b-c) ≤ a+(b-c) by linarith),
      max_eq_left (show a+(b-c) ≤ a-c+b by linarith)]
  linarith

end Near
end near

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Idle
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl

theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim

theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)

end Idle

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Numeric
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Parameters and bit costs for the Sensor target
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

theorem cardI : (card s.sensor.I : ℝ) = (s.k : ℝ)^s.b * card s.I := by
  simp [sensor, Idle.target, raw, Extra]

theorem cardX : (card s.sensor.X : ℝ) = (s.k : ℝ)^s.b := by
  simp [sensor, Idle.target, raw, XGrid, b]

theorem cardY : (card s.sensor.Y : ℝ) = (s.k : ℝ)^s.h := by
  simp [sensor, Idle.target, raw, YGrid, h]

theorem cardZ : (card s.sensor.Z : ℝ) = (2*(s.k : ℝ))^s.b := by
  simp [sensor, Idle.target, raw, ZGrid, b]

theorem bitX : s.sensor.bitX = s.b * s.bits := by
  rw [Target.bitX, s.cardX, logb_pow]
  rfl

theorem bitY : s.sensor.bitY = s.h * s.bits := by
  rw [Target.bitY, s.cardY, logb_pow]
  rfl

private theorem log2_low : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at this
  linarith

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log2_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]

private theorem logb_high {x : ℝ} (hx : 0 ≤ log x) : logb 2 x ≤ 2 * log x := by
  rw [logb, div_le_iff₀ log2_pos]
  nlinarith [log2_low]

private theorem rate (w : ℝ) : (2 : ℝ) ^ (w * s.bits) = exp (w * log s.k) := by
  rw [rpow_def_of_pos (by norm_num), bits, logb]
  congr 1
  field_simp [log2_pos.ne']

namespace Valid

variable {s} (v : s.Valid)
include v

theorem slack100 : 100 ≤ s.Λ := by
  have hb : (0 : ℝ) ≤ s.b := by positivity
  have hh : (0 : ℝ) ≤ s.h := by positivity
  linarith [v.slack]

theorem slack1 : 1 ≤ s.Λ := (by norm_num : (1 : ℝ) ≤ 100).trans v.slack100

theorem slack0 : 0 < s.Λ := zero_lt_one.trans_le v.slack1

theorem slack_sum : (s.b : ℝ) + s.h ≤ s.Λ := by linarith [v.slack]

theorem slack_b : (s.b : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_right (by positivity)).trans v.slack_sum

theorem slack_h : (s.h : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_left (by positivity)).trans v.slack_sum

theorem rise {n : ℕ} (hn : 1 ≤ n) : s.Λ ≤ s.Λ^n := by
  simpa using pow_le_pow_right₀ v.slack1 hn

theorem square_big : 10000 ≤ s.Λ^2 := by nlinarith [v.slack100]

theorem log_low {n : ℕ} (hn : n ≤ 100) : s.Λ^n ≤ log s.k :=
  (pow_le_pow_right₀ v.slack1 hn).trans v.size

theorem log_slack : s.Λ ≤ log s.k := (v.rise (by decide)).trans v.size

theorem log_pos : 0 < log s.k := v.slack0.trans_le v.log_slack

theorem k_one : (1 : ℝ) ≤ s.k :=
  (lt_of_not_ge fun e => v.log_pos.not_ge (log_nonpos (by positivity) e)).le

theorem k_pos : (0 : ℝ) < s.k := zero_lt_one.trans_le v.k_one

theorem k_nat : 0 < s.k := by exact_mod_cast v.k_pos

theorem k_log : log s.k ≤ (s.k : ℝ) :=
  (log_le_sub_one_of_pos v.k_pos).trans (sub_le_self _ zero_le_one)

theorem k_slack : s.Λ ≤ s.k := v.log_slack.trans v.k_log

theorem idle_one : (1 : ℝ) ≤ card s.I := by
  let := v.idle
  exact_mod_cast (Fintype.card_pos (α := s.I))

theorem idle_pos : (0 : ℝ) < card s.I := zero_lt_one.trans_le v.idle_one

theorem L_pow {n : ℕ} (hn : n ≤ s.b + 1) : (s.k : ℝ)^n ≤ s.L := by
  apply (pow_le_pow_right₀ v.k_one hn).trans
  apply le_trans _ v.length
  have kp := pow_nonneg v.k_pos.le (s.b+1)
  linarith [log_nonneg v.idle_one]

theorem L_sq : (s.k : ℝ)^2 ≤ s.L :=
  v.L_pow (by have := v.pos; omega)

theorem L_k : (s.k : ℝ) ≤ s.L := by
  simpa using (v.L_pow (n := 1) (by omega))

theorem L_pos : 0 < s.L := v.k_pos.trans_le v.L_k

theorem log_bits : log s.k ≤ s.bits := by
  rw [bits, logb, le_div_iff₀ log2_pos]
  exact mul_le_of_le_one_right v.log_pos.le log2_high

theorem bits_pos : 0 < s.bits := v.log_pos.trans_le v.log_bits

theorem bitI : s.sensor.bitI = s.b * s.bits + logb 2 (card s.I) := by
  rw [Target.bitI, s.cardI, logb_mul (pow_ne_zero _ v.k_pos.ne') v.idle_pos.ne', logb_pow]
  rfl

theorem bitZ : s.sensor.bitZ = s.b + s.sensor.bitX := by
  have log2 : logb 2 2 = 1 := div_self log2_pos.ne'
  rw [Target.bitZ, s.cardZ, logb_pow, logb_mul (by norm_num) v.k_pos.ne',
    log2, mul_add, mul_one, s.bitX]
  rfl

theorem gamma_pos : 0 < s.sensor.γ :=
  div_pos (pow_pos v.slack0 _) v.bits_pos

theorem state : s.sensor.N ≤ s.sensor.L := by
  rw [Target.N, Target.M, v.bitI, s.bitX, s.bitY, ← add_mul]
  have hid := log_nonneg v.idle_one
  have I := logb_high hid
  have bits := v.bits_pos
  have sq := pow_le_pow_right₀ v.k_one (show 2 ≤ s.b + 1 by have := v.pos; omega)
  have B : s.Λ * s.bits ≤ 2 * (s.k : ℝ)^2 := calc
    _ ≤ (s.k : ℝ) * (2 * (s.k : ℝ)) :=
      mul_le_mul v.k_slack
        ((logb_high v.log_pos.le).trans (by gcongr; exact v.k_log))
        bits.le v.k_pos.le
    _ = _ := by ring
  change _ ≤ s.L
  linarith [mul_le_mul_of_nonneg_right v.slack_sum bits.le,
    mul_le_mul_of_nonneg_right v.slack_b bits.le, v.length, sq_nonneg (s.k : ℝ)]

theorem gap : 1000 * s.sensor.C ≤
    s.sensor.γ * (s.sensor.bitX + 2 * s.sensor.bitY - s.sensor.ν - 2 * s.sensor.τ) := by
  rw [s.bitX, s.bitY]
  have f := v.slack0
  have b := v.bits_pos
  simp only
  have cube : 4000 ≤ s.Λ^3 := calc
    _ ≤ s.Λ^2 := le_trans (by norm_num) v.square_big
    _ ≤ _ := pow_le_pow_right₀ v.slack1 (by decide)
  calc
    _ ≤ s.Λ^3 / 4 * s.Λ^4 := by gcongr; linarith
    _ = _ := by field_simp <;> ring

theorem excess : s.sensor.γ * s.sensor.M ≤ s.sensor.R := by
  have b := v.bits_pos
  rw [Target.M, s.bitX, s.bitY, ← add_mul]
  simp only [R]
  calc
    _ = s.Λ^8 * ((s.b : ℝ) + s.h) := by field_simp
    _ ≤ s.Λ^8 * s.Λ^2 :=
      mul_le_mul_of_nonneg_left (v.slack_sum.trans (v.rise (by decide)))
        (pow_nonneg v.slack0.le _)
    _ = _ := by ring

theorem valid_sensor : s.sensor.Valid where
  idle := by
    have : (0 : ℝ) < card s.sensor.I := by
      rw [s.cardI]
      exact mul_pos (pow_pos v.k_pos _) v.idle_pos
    exact Fintype.card_pos_iff.mp (by exact_mod_cast this)
  read := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  swap := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  inj_left w x y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_right_cancel (m := (w i).val) h)
  inj_right x w y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_left_cancel (n := (x i).val) h)
  expansion := by
    rw [v.bitZ, add_comm]
    exact add_le_add le_rfl (v.slack_b.trans (v.rise (n := 4) (by decide)))
  slope_pos := v.gamma_pos
  slope := by
    rw [show s.sensor.γ = _ / s.bits from rfl, div_le_iff₀ v.bits_pos]
    have low := (v.log_low (n := 9) (by decide)).trans v.log_bits
    have nn := pow_nonneg v.slack0.le 8
    linarith [mul_le_mul_of_nonneg_right v.slack100 nn]
  cells := by
    have hb : (1 : ℝ) ≤ s.b := by exact_mod_cast v.pos
    change 0 ≤ (_ - _) * s.bits
    exact mul_nonneg (by linarith [inv_le_one_of_one_le₀ v.slack1]) v.bits_pos.le
  slants := by
    have := v.slack0
    have := v.bits_pos
    change 0 ≤ (_ + _) * s.bits
    positivity
  slack := by
    change 10 ≤ s.Λ^4
    linarith [v.slack100, v.rise (n := 4) (by decide)]
  gap := v.gap
  slack_le := pow_le_pow_right₀ v.slack1 (by decide : 4 ≤ 10)
  excess := v.excess
  excess_le := (v.log_low (n := 10) (by decide)).trans (v.k_log.trans v.L_k)
  state := v.state
  catalyst := by
    rw [s.cardX]
    exact v.L_pow (by omega)

theorem M_eq : (2 : ℝ)^s.sensor.M = (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.M, rpow_add (by norm_num), Target.bitX, Target.bitY, s.cardX, s.cardY,
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _),
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _), pow_add]

theorem N_eq : (2 : ℝ)^s.sensor.N =
    (s.k : ℝ)^s.b * card s.I * (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.N, rpow_add (by norm_num), Target.bitI, s.cardI, v.M_eq,
    rpow_logb (by norm_num) (by norm_num) (mul_pos (pow_pos v.k_pos _) v.idle_pos)]

theorem budget_sensor :
    card s.Extra * s.budget ≤ s.sensor.rankBudget := by
  have loss : exp (-(s.Λ^12)) ≤ (2 : ℝ)^(-(1000*s.sensor.R)) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_neg, neg_le_neg_iff]
    change log 2 * (1000 * s.Λ^10) ≤ s.Λ^12
    rw [← mul_assoc, show s.Λ^12 = s.Λ^2 * s.Λ^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [log2_high, v.square_big])
      (pow_nonneg v.slack0.le _)
  rw [budget, Target.rankBudget, sub_eq_add_neg, rpow_add (by norm_num),
    rpow_add (by norm_num), v.N_eq, v.M_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by positivity))
  simp only [Extra, Fintype.card_fin, Nat.cast_pow, two_mul, pow_add]
  apply le_of_eq
  ring

/-! ## Terminal costs -/

private theorem pad {n : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (d : ℕ) (hd : d ≤ s.b) :
    ((s.k : ℝ) + n)^d ≤ exp (2*s.Λ^2) * (s.k : ℝ)^d := by
  have sum : (s.k : ℝ) + n ≤ exp (2*s.Λ) * s.k := by
    calc
      _ ≤ (1 + exp s.Λ) * s.k := by linarith
      _ ≤ _ := by
        rw [two_mul, exp_add]
        have h : 2 ≤ exp s.Λ := by linarith [v.slack1, add_one_le_exp s.Λ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) v.k_pos.le
  refine (pow_le_pow_left₀ (by positivity) sum _).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have : (d : ℝ) ≤ s.Λ := (Nat.cast_le.mpr hd).trans v.slack_b
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [v.slack0]))
    (by positivity)

private theorem reserve : 100*s.Λ^2 ≤ s.Λ⁻¹ * log s.k := by
  rw [← div_eq_inv_mul, le_div_iff₀ v.slack0]
  have low := v.log_low (n := 4) (by decide)
  linarith [mul_le_mul_of_nonneg_right v.slack100 (pow_nonneg v.slack0.le 3)]

theorem count {n d : ℕ} {g : ℝ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b)
    (hg₀ : 0 ≤ g)
    (hg : g * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)) :
    g * ((s.k : ℝ) + n)^d ≤ (2 : ℝ)^s.sensor.ν := by
  refine (mul_le_mul_of_nonneg_left (v.pad hn d hd) hg₀).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [← exp_add, show s.sensor.ν = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.square_big]

private theorem double : 2 * exp s.Λ ≤ exp (2*s.Λ) := by
  rw [two_mul s.Λ, exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [v.slack1, add_one_le_exp s.Λ]) (exp_pos _).le

theorem slant : 2 * exp s.Λ * (s.k : ℝ)^s.h ≤ (2 : ℝ)^s.sensor.τ := by
  refine (mul_le_mul_of_nonneg_right v.double (by positivity)).trans ?_
  conv_lhs => rhs; rw [← exp_log v.k_pos, ← exp_nat_mul]
  rw [← exp_add, show s.sensor.τ = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.rise (n := 2) (by decide), v.slack0]

/-- Mass bound using actual slant, not its budget. -/
theorem mass {n d : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b) :
    ((s.k : ℝ)+n)^d *
      ((s.k : ℝ)^(s.b-d) * (exp s.Λ * card s.I * (s.k : ℝ)^s.b)) *
      (2 * exp s.Λ * (s.k : ℝ)^s.h)
      ≤ (2 : ℝ)^(s.sensor.N + s.sensor.C) := by
  have cost : exp (2*s.Λ^2) * exp s.Λ * (2 * exp s.Λ) ≤ (2 : ℝ)^s.sensor.C := by
    refine (mul_le_mul_of_nonneg_left v.double (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, rpow_def_of_pos (by norm_num), exp_le_exp]
    change _ ≤ log 2 * s.Λ^4
    have h4 := pow_nonneg v.slack0.le 4
    linarith [mul_le_mul_of_nonneg_right v.square_big (sq_nonneg s.Λ),
      v.rise (n := 2) (by decide), mul_le_mul_of_nonneg_right log2_low h4]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.pad hn d hd) (by positivity)) (by positivity)).trans ?_
  rw [rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [v.N_eq, pow_add]
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Nat.sub_add_cancel hd, pow_add]
  apply le_of_eq
  ring

theorem vertical {n : ℕ} (hn : log n ^ 4 ≤ log s.k) :
    2 * √s.sensor.γ * logb 2 n ≤ s.sensor.C ∧ logb 2 n ≤ s.sensor.L := by
  have hn₀ : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · exact log_nonneg (by exact_mod_cast h)
  have a : 16 * log n ^ 2 ≤ log s.k := by
    have low := v.log_low (n := 2) (by decide)
    linarith [sq_nonneg (log n ^ 2 - 16), v.square_big]
  constructor
  · refine (mul_le_mul_of_nonneg_left (logb_high hn₀) (by positivity)).trans ?_
    have c : 0 ≤ s.sensor.C := pow_nonneg v.slack0.le 4
    apply (sq_le_sq₀ (by positivity) c).mp
    rw [mul_pow, mul_pow, sq_sqrt v.gamma_pos.le]
    calc
      _ = s.sensor.γ * (16 * log n ^ 2) := by ring
      _ ≤ s.sensor.γ * s.bits :=
        mul_le_mul_of_nonneg_left (a.trans v.log_bits) v.gamma_pos.le
      _ = _ := by
        change s.Λ ^ 8 / s.bits * s.bits = (s.Λ^4)^2
        rw [div_mul_cancel₀ _ v.bits_pos.ne', ← pow_mul]
  · apply (logb_high hn₀).trans
    apply le_trans _ (v.k_log.trans v.L_k)
    linarith [v.log_slack, v.slack100, sq_nonneg (log n - 1)]

end Valid

/-! ## Good costs -/

namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v

theorem fee_ge (hq : 0 ≤ q) : q ≤ s.fee q := by
  have add : q ≤ s.L + q := le_add_of_nonneg_left v.L_pos.le
  exact add.trans (le_mul_of_one_le_left (hq.trans add) (one_le_pow₀ v.slack1))

theorem coeff_cost (hq : 0 ≤ q) {a r : ℕ} (ha₁ : (a : ℝ) ≤ s.Λ) (hr : r ≤ 3*s.k) :
    a * (r * (2 * ((3*s.k : ℕ) : ℝ) + 1)) ≤ s.fee q := by
  have slack := v.slack0
  have r' : (r : ℝ) ≤ 3*s.k := by exact_mod_cast hr
  push_cast
  calc
    _ ≤ s.Λ * ((3*s.k) * (7*s.k)) := by
      gcongr
      linarith [v.k_one]
    _ = s.Λ * 21 * (s.k : ℝ)^2 := by ring
    _ ≤ s.Λ^2 * (s.L + q) := by
      rw [sq s.Λ]
      gcongr
      · linarith [v.slack100]
      · linarith [v.L_sq]

theorem sample_cost (hq : 0 ≤ q) :
    s.b * (s.k * (2 * ((3*s.k : ℕ) : ℝ) + 2) + ((s.k - 1 : ℕ) : ℝ) * (q / s.k))
      ≤ s.fee q := by
  have slack := v.slack0
  have qk := div_nonneg hq v.k_pos.le
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ s.Λ * (s.k * (8*s.k) + s.k * (q / s.k)) := by
      gcongr
      · exact v.slack_b
      · linarith [v.k_one]
      · omega
    _ = s.Λ * (8 * (s.k : ℝ)^2 + q) := by
      rw [mul_div_cancel₀ _ v.k_pos.ne']
      ring
    _ ≤ s.Λ * (s.Λ * (s.L + q)) := by
      rw [mul_add _ s.L]
      gcongr
      · linarith [v.slack100]
      · exact v.L_sq
      · exact le_mul_of_one_le_left hq v.slack1
    _ = _ := by rw [← mul_assoc, ← sq, fee]

theorem threshold_fee (hq : 0 ≤ q) :
    14 * s.fee q + s.R^100 * s.L ≤ s.threshold q := by
  have big := v.rise (n := 10) (by decide)
  have R₂ : s.Λ ^ 2 ≤ s.R := pow_le_pow_right₀ v.slack1 (by decide)
  have R₁ : 1 ≤ s.R := v.slack1.trans big
  have R₀ := pow_nonneg (zero_le_one.trans R₁) 100
  have le : s.Λ^2 ≤ s.R^100 := by
    apply R₂.trans
    simpa using pow_le_pow_right₀ R₁ (show 1 ≤ 100 by decide)
  have c : 14 * s.Λ^2 + s.R^100 ≤ s.R^101 := calc
    _ ≤ s.R^100 * 15 := by linarith
    _ ≤ s.R^100 * s.R := mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (v.slack100.trans big)) R₀
    _ = _ := (pow_succ _ _).symm
  calc
    _ ≤ (14 * s.Λ^2 + s.R^100) * (s.L + q) := by
      rw [add_mul, mul_assoc, fee]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) R₀)
    _ ≤ _ := mul_le_mul_of_nonneg_right c (add_nonneg v.L_pos.le hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Grid_Vandermonde
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroCompletedAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Vandermonde transforms on finite grids

`vander n z`: rows indexed by samples `i : ι`, columns powers `0,...,n-1`. Entry
`z i ^ j` at `(i,j)`. The Lagrange matrix is inverse when there are exactly
`n` distinct samples. We bundle this change of basis in `vanderCoord`, and
estimate its norm. Logs in the estimates are natural.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open Finset Matrix Polynomial
open MatrixApprox

variable {ι R K : Type*} {n : ℕ}

section Vander
variable [CommSemiring R] (z : ι → R)

theorem vander_apply (i : ι) (j : Fin n) : vander n z i j = z i ^ (j : ℕ) := rfl

theorem vander_mulVec_coeff {p : R[X]} (hp : p.natDegree < n) :
    vander n z *ᵥ (fun j => p.coeff j) = fun i => p.eval (z i) := by
  ext i
  rw [eval_eq_sum_range' hp, ← Fin.sum_univ_eq_sum_range]
  simp only [mulVec, dotProduct, vander_apply]
  exact sum_congr rfl fun j _ => mul_comm _ _

end Vander

section Interp
variable [Field K] [Fintype ι] {z : ι → K}

theorem lagrange_apply [DecidableEq ι] (j : Fin n) (i : ι) :
    lagrange n z j i = (Lagrange.basis univ z i).coeff j := by
  unfold lagrange
  rw [of_apply]
  congr!

theorem vander_mul_lagrange_of_le [DecidableEq ι] (hc : Fintype.card ι ≤ n)
    (hz : Function.Injective z) :
    vander n z * lagrange n z = 1 := by
  ext i j
  simp only [Matrix.mul_apply, lagrange_apply, Matrix.one_apply]
  have hd : (Lagrange.basis univ z j).natDegree < n := by
    rw [Lagrange.natDegree_basis hz.injOn (mem_univ j), card_univ]
    exact (Nat.pred_lt (Fintype.card_pos_iff.mpr ⟨j⟩).ne').trans_le hc
  refine (congrFun (vander_mulVec_coeff z hd) i).trans ?_
  split
  · subst j
    exact Lagrange.eval_basis_self hz.injOn (mem_univ i)
  · exact Lagrange.eval_basis_of_ne (Ne.symm ‹_›) (mem_univ i)

end Interp

/-! ## Bounds

We first bound the Lagrange coefficients for an absolute value. The parameter
`c` in `v(x-y) ≤ c * max(v x, v y)` can be set to 2 in general or 1 if nonarchimedean.
-/

section Abv
variable [Field K] {v : AbsoluteValue K ℝ} {c : ℝ}
  (hsub : ∀ x y, v (x - y) ≤ c * max (v x) (v y))
include hsub

private theorem c_nonneg : 0 ≤ c := by
  have : 1 ≤ c := by simpa using hsub 1 0
  exact zero_le_one.trans this

private theorem bound_divisor_mul (x y : K) {p : K[X]} {M : ℝ}
    (hp : ∀ k, v (p.coeff k) ≤ M) (k : ℕ) :
    v ((Lagrange.basisDivisor x y * p).coeff k)
      ≤ ((v (x - y))⁻¹ * c * max 1 (v y)) * M := by
  rw [Lagrange.basisDivisor, mul_assoc, sub_mul, coeff_C_mul, coeff_sub, coeff_C_mul,
    map_mul, map_inv₀, mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (v.nonneg _))
  refine (hsub _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (c_nonneg hsub)
  have hM := (v.nonneg _).trans (hp k)
  rw [max_mul_of_nonneg _ _ hM, one_mul, map_mul]
  refine max_le_max ?_ (mul_le_mul_of_nonneg_left (hp k) (v.nonneg _))
  cases k with
  | zero => simpa using hM
  | succ k => rw [coeff_X_mul]; exact hp k

theorem abv_basis_coeff [DecidableEq ι] (s : Finset ι) (z : ι → K) (i : ι) (k : ℕ) :
    v ((Lagrange.basis s z i).coeff k) ≤
      ∏ p ∈ s.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  unfold Lagrange.basis
  induction s.erase i using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [coeff_one]
  | @insert a t hat ih =>
    rw [prod_insert hat, prod_insert hat]
    exact bound_divisor_mul hsub _ _ ih _

theorem abv_lagrange [Fintype ι] [DecidableEq ι] (z : ι → K) (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤
      ∏ p ∈ univ.erase i, ((v (z i - z p))⁻¹ * c * max 1 (v (z p))) := by
  rw [lagrange_apply]
  exact abv_basis_coeff hsub _ _ _ _

open Real (exp)

theorem abv_lagrange_le_exp [Fintype ι] {z : ι → K} {C h b : ℝ}
    (hc : c ≤ exp C)
    (hh : 0 ≤ h) (hv : ∀ i, v (z i) ≤ exp h)
    (hs : ∀ i i', i ≠ i' → exp (-b) ≤ v (z i - z i'))
    (j : Fin n) (i : ι) :
    v (lagrange n z j i) ≤ exp ((Fintype.card ι - 1 : ℝ) * (C + h + b)) := by
  classical
  refine (abv_lagrange hsub z j i).trans ?_
  have hcard : (Fintype.card ι - 1 : ℝ) = (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ,
      Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩), Nat.cast_one]
  rw [hcard, Real.exp_nat_mul, ← prod_const]
  have c0 := c_nonneg hsub
  apply Finset.prod_le_prod
  · exact fun _ _ => mul_nonneg (mul_nonneg (inv_nonneg.mpr (v.nonneg _)) c0) (by positivity)
  intro p hpi
  have hb : (v (z i - z p))⁻¹ ≤ exp b := by
    simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) (hs i p (mem_erase.mp hpi).1.symm)
  rw [add_comm _ b, ← add_assoc, Real.exp_add, Real.exp_add]
  exact mul_le_mul (mul_le_mul hb hc c0 (by positivity))
    (max_le (Real.one_le_exp hh) (hv p)) (by positivity) (by positivity)

end Abv

open Real (exp)

section Norm
variable [NormedField K] {z : ι → K} {h : ℝ}

theorem Tame.injective (hz : Tame h z) : Function.Injective z := by
  intro i i' he
  by_contra hne
  have := (Real.exp_pos _).trans_le (hz.sep _ _ hne)
  simp [he] at this

variable [Fintype ι]

theorem Tame.small_lagrange (hz : Tame h z) :
    MatSmall (Fintype.card ι * (2 * h + 1)) (lagrange n z) := by
  have hsub : ∀ x y : K, ‖x - y‖ ≤ 2 * max ‖x‖ ‖y‖ := by
    intro x y
    rw [two_mul]
    exact (norm_sub_le x y).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  have hc : 2 ≤ exp 1 := (one_add_one_eq_two).symm.le.trans (Real.add_one_le_exp 1)
  intro j i
  refine (abv_lagrange_le_exp (v := NormedField.toAbsoluteValue K) hsub hc hz.nonneg
    hz.norm_le hz.sep j i).trans (Real.exp_le_exp.mpr ?_)
  linarith [hz.nonneg]

end Norm

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_Grid_Mv
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Multivariate Lagrange interpolation with coefficient bounds

For an affine box grid with finitely many nodes on each axis, take the
tensor product of the univariate basis. Here we package the basis elements
as polynomials; we take the number of nodes the same on each axis.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Grid

open MvPolynomial

variable {B ι K : Type*} [Fintype B] [Fintype ι]

theorem toExp_injective {n : ℕ} :
    Function.Injective (toExp (B := B) (n := n)) :=
  fun _ _ h => funext fun b => Fin.ext (DFunLike.congr_fun h b)

local notation "n" => Fintype.card ι

section
variable [Field K]

variable (z : B → ι → K) (i : B → ι)

theorem coeff_toExp_mvL (e : B → Fin n) :
    coeff (toExp e) (mvL z i) = ∏ b : B, lagrange n (z b) (e b) (i b) := by
  classical
  simp [mvL, coeff_sum, coeff_monomial, toExp_injective.eq_iff]

theorem support_mvL {m : B →₀ ℕ} (hm : m ∈ (mvL z i).support) :
    ∃ e : B → Fin n, toExp e = m := by
  classical
  by_contra! h
  rw [mem_support_iff] at hm
  exact hm (by simp [mvL, coeff_sum, coeff_monomial, h])

theorem degreeOf_mvL (b : B) : degreeOf b (mvL z i) < n := by
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨i b⟩
  apply lt_of_le_of_lt _ (Nat.pred_lt hn.ne')
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  exact Nat.le_pred_of_lt (e b).isLt

theorem totalDegree_mvL : (mvL z i).totalDegree ≤ Fintype.card B * (n - 1) := by
  apply Finset.sup_le
  intro m hm
  obtain ⟨e, rfl⟩ := support_mvL z i hm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finset.card_univ (α := B), ← smul_eq_mul,
    ← Finset.sum_const]
  exact Finset.sum_le_sum fun b _ => Nat.le_pred_of_lt (e b).isLt

theorem eval_mvL (x : B → K) :
    eval x (mvL z i) =
      ∏ b, ∑ j : Fin n, x b ^ j.val * lagrange n (z b) j (i b) := by
  classical
  rw [mvL, map_sum, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_comm,
    ← Finset.prod_mul_distrib]
  rfl

variable {z}

theorem eval_mvL_grid [DecidableEq (B → ι)] (hz : ∀ b, Function.Injective (z b))
    (j : B → ι) :
    eval (fun b => z b (j b)) (mvL z i) = if j = i then 1 else 0 := by
  classical
  rw [eval_mvL]
  have h (b : B) :
      (∑ k : Fin n, z b (j b) ^ k.val * lagrange n (z b) k (i b)) =
      if j b = i b then 1 else 0 := by
    change (vander n (z b) * lagrange n (z b)) (j b) (i b) = _
    rw [vander_mul_lagrange_of_le le_rfl (hz b), Matrix.one_apply]
  simp_rw [h]
  split
  · subst j; simp
  · rename_i hne
    obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- Interpolation formula on a box grid. -/
theorem mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) :
    ∑ i : B → ι, C (eval (fun b => z b (i b)) p) * mvL z i = p := by
  classical
  rw [← sub_eq_zero]
  apply eq_zero_of_eval_zero_at_prod_finset _ (fun b => Finset.univ.image (z b))
  · intro b
    rw [Finset.card_image_of_injective _ (hz b), Finset.card_univ]
    apply (degreeOf_sub_le ..).trans_lt
    refine max_lt ?_ (hp b)
    apply (degreeOf_sum_le ..).trans_lt
    have hn := (Nat.zero_le _).trans_lt (hp b)
    rw [Finset.sup_lt_iff hn]
    intro i _
    apply (degreeOf_mul_le ..).trans_lt
    rw [degreeOf_C, zero_add]
    exact degreeOf_mvL ..
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    choose i hi using hx
    rw [← show (fun b => z b (i b)) = x from funext hi]
    simp [eval_mvL_grid _ hz]

theorem eval_mvL_interp [DecidableEq B] (hz : ∀ b, Function.Injective (z b))
    {p : MvPolynomial B K} (hp : ∀ b, degreeOf b p < n) (x : B → K) :
    ∑ i : B → ι, eval (fun b => z b (i b)) p * eval x (mvL z i) = eval x p := by
  simpa only [map_sum, map_mul, eval_C] using congrArg (eval x) (mvL_interp hz hp)

end

open Real (exp)

theorem norm_coeff_mvL [NormedField K] {h : ℝ} {z : B → ι → K}
    (hz : ∀ b, Tame h (z b)) (i : B → ι) (m : B →₀ ℕ) :
    ‖coeff m (mvL z i)‖ ≤ exp (Fintype.card B * (n * (2 * h + 1))) := by
  by_cases h0 : coeff m (mvL z i) = 0
  · rw [h0, norm_zero]; exact (Real.exp_pos _).le
  obtain ⟨e, rfl⟩ := support_mvL z i (mem_support_iff.mpr h0)
  rw [coeff_toExp_mvL, norm_prod, Real.exp_nat_mul,
    ← Finset.card_univ (α := B), ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun b _ => (hz b).small_lagrange ..

end OAI.NumberTheory.Transcendence.Grid
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Gauge.mat_one _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.run_nil _root_.OAI.NumberTheory.Transcendence.PolyAction.affMat_one
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

open MvPolynomial

variable [CommSemiring R] [CommSemiring S]

lemma coeffVec_apply (m : Mon σ d) (p : MvPolynomial σ R) : coeffVec d p m = coeff m.val p :=
  rfl

lemma coeffVec_ext {p q : MvPolynomial σ R} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : coeffVec d p = coeffVec d q) : p = q := by
  ext m
  by_cases hm : m.degree ≤ d
  · exact congrFun h ⟨m, hm⟩
  · have H (r : MvPolynomial σ R) (hr : r.totalDegree ≤ d) : coeff m r = 0 := by
      by_contra hn
      exact hm ((le_totalDegree (mem_support_iff.mpr hn)).trans hr)
    exact (H p hp).trans (H q hq).symm

variable [Finite σ]

lemma fromCoeffs_apply (c : Mon σ d → R) :
    fromCoeffs c = ∑ m, monomial m.val (c m) :=
  rfl

lemma totalDegree_fromCoeffs (c : Mon σ d → R) :
    (fromCoeffs c).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun m _ => (totalDegree_monomial_le _ _).trans m.le

@[simp] lemma coeffVec_fromCoeffs (c : Mon σ d → R) : coeffVec d (fromCoeffs c) = c := by
  classical
  funext m
  simp [coeffVec_apply, fromCoeffs_apply, coeff_sum_apply, Mon.val_injective.eq_iff]

@[simp] lemma fromCoeffs_coeffVec {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    fromCoeffs (coeffVec d p) = p :=
  coeffVec_ext (totalDegree_fromCoeffs _) hp (coeffVec_fromCoeffs _)

lemma eval₂Hom_fromCoeffs (f : R →+* S) (x : σ → S) (c : Mon σ d → R) :
    eval₂Hom f x (fromCoeffs c) = (fun m => f (c m)) ⬝ᵥ evalVec d x := by
  simp only [fromCoeffs_apply, map_sum, eval₂Hom_monomial, dotProduct, evalVec]

lemma eval_fromCoeffs (x : σ → R) (c : Mon σ d → R) :
    eval x (fromCoeffs c) = c ⬝ᵥ evalVec d x :=
  eval₂Hom_fromCoeffs (.id R) x c

lemma coeffVec_dotProduct (x : σ → R) {p : MvPolynomial σ R} (hp : p.totalDegree ≤ d) :
    coeffVec d p ⬝ᵥ evalVec d x = eval x p := by
  rw [← eval_fromCoeffs, fromCoeffs_coeffVec hp]

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of polynomial substitutions

Generic composition and evaluation laws, under a closure condition `ClosedOn` checking
support containment in a chosen monomial list. Their affine specializations on the
monomials of degree `≤ d` have no side conditions.

Also weight estimates for supports, including the following flag preservation. Given
weights per variable, if nonzero entries in the affine map entail input weight ≤
output weight (taking input weight zero for translations), then nonzero entries of
its monomial substitution matrix also entail input weight ≤ output weight (for
additive weights on monomials).

`AGL.sym` is the representation of the affine group on monomial values.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ υ : Type*} {R S : Type*} {I J K : Type*} {d : ℕ}

section

variable [CommMonoid R] [CommMonoid S]

lemma monoEval_add (m n : σ →₀ ℕ) (x : σ → R) :
    monoEval (m + n) x = monoEval m x * monoEval n x := by
  unfold monoEval
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

end

open MvPolynomial
open scoped Matrix

variable [CommSemiring R] [CommSemiring S]

section subMat

variable (out : I → τ →₀ ℕ) (inp : J → σ →₀ ℕ) (f : τ → MvPolynomial σ R)

variable {out inp f}

variable [Fintype J]

lemma ClosedOn.sum_monomial (h : ClosedOn out inp f) (hi : Function.Injective inp) (i : I) :
    ∑ j, monomial (inp j) (subMat out inp f i j) = monoEval (out i) f :=
  sum_monomial_coeff_on inp hi _ (h i)

end subMat

section affine

variable [Fintype σ] (M : Matrix τ σ R) (b : τ → R)

lemma eval_affine (x : σ → R) (i : τ) :
    eval x (affine M b i) = (M *ᵥ x + b) i :=
  eval₂Hom_affine M b (.id R) x i

lemma totalDegree_bind₁_affine_le (p : MvPolynomial τ R) :
    (bind₁ (affine M b) p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_bind₁_le (totalDegree_affine_le M b) p

end affine

section affMat

variable [Fintype σ] (d : ℕ) (M : Matrix τ σ R) (b : τ → R)

lemma fromCoeffs_affMat (m : Mon τ d) :
    fromCoeffs (affMat d M b m) = monoEval m.val (affine M b) :=
  (closedOn_affine d M b).sum_monomial Mon.val_injective m

end affMat

end OAI.NumberTheory.Transcendence.PolyAction

/-!
## Affine group on monomials

The representation on monomial evaluations and its polynomial formula.
In positive characteristic, still uses ordinary monomials (do not identify
it with a symmetrized tensor power via division).
-/
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Samples
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Resolving samples and plane covers

Interpolation criteria and stability rules. Also estimates for the
multivariate Lagrange basis, and affine-plane covering criteria.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open MvPolynomial
open Fintype (card)
open Real (exp)
open scoped Matrix

namespace Grid
variable {B ι K : Type*} [Fintype B] [Fintype ι] [NormedField K]
  {z : B → ι → K} {x : B → K} {h t : ℝ}

theorem norm_eval_mvL (hz : ∀ b, Tame h (z b)) (ht : 0 ≤ t) (hx : ∀ b, ‖x b‖ ≤ exp t)
    (i : B → ι) :
    ‖eval x (mvL z i)‖ ≤
      exp (card B * (card ι * (2*h+2) + ((card ι - 1 : ℕ) : ℝ)*t)) := by
  rw [eval_mvL, norm_prod, Real.exp_nat_mul, ← Finset.card_univ (α := B),
    ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro b _
  let D := exp (((card ι - 1 : ℕ) : ℝ) * t) * exp (card ι * (2*h+1))
  refine (norm_sum_le _ _).trans ?_
  have hj (j : Fin (card ι)) : ‖x b‖ ^ j.val ≤ exp (((card ι - 1 : ℕ) : ℝ) * t) := by
    rw [Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hx b) _).trans
      (pow_le_pow_right₀ (Real.one_le_exp ht) (Nat.le_pred_of_lt j.isLt))
  refine (Finset.sum_le_card_nsmul _ _ D (fun j _ => ?term)).trans ?_
  case term =>
    rw [norm_mul, norm_pow]
    exact mul_le_mul (hj j) ((hz b).small_lagrange j _) (norm_nonneg _) (Real.exp_nonneg _)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hc : (card ι : ℝ) ≤ exp (card ι) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hc (show 0 ≤ D by unfold D; positivity)).trans ?_
  unfold D
  rw [← Real.exp_add, ← Real.exp_add]
  exact (congrArg exp (by ring)).le

end Grid

namespace Grid

theorem norm_natCast_sub_ge_one (i j : ℕ) (hij : i ≠ j) :
    1 ≤ ‖(i : ℂ) - j‖ := by
  rcases lt_or_gt_of_ne hij with lt|gt
  · rw [norm_sub_rev, ← Nat.cast_sub lt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt lt
  · rw [← Nat.cast_sub gt.le, Complex.norm_natCast]
    exact_mod_cast Nat.sub_pos_of_lt gt

theorem unitPoint_tame (n : ℕ) : Tame n (unitPoint n) where
  nonneg := by positivity
  norm_le i := (unitPoint_norm i).trans (Real.one_le_exp (by positivity))
  sep i j h := by
    have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    rw [unitPoint, unitPoint, ← sub_div, norm_div, Complex.norm_natCast, Real.exp_neg,
      ← one_div]
    exact div_le_div₀ (norm_nonneg _) (norm_natCast_sub_ge_one _ _ (mt Fin.ext h)) hn
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

end Grid

end OAI.NumberTheory.Transcendence
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Encode
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec

theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]

theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u

theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl

end Spans

theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))

theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _

theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega

theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]

variable [Fintype σ]

theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w

theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)

theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))

theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring

theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)

theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)

namespace Valid

variable {s} (v : s.Valid) {q : ℝ}
include v

theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))

theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)

theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Chain
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composable chains of rectangular matrices, first acts first

`msteps A n` is `A (n-1) * ... * A 0`; the intermediate dimensions may vary.
See `Near.msteps` for approximation given size and precision budgets.

For the useful special case of square matrices we also give versions
for the product of a mapped list (first acts last).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

section list

variable {K : Type*}

variable {i j : Type*} [Fintype i] [DecidableEq i]
variable {l : List j} {A B : j → Matrix i i K} {a d r c : ℝ}

variable [NormedField K]

theorem MatSmall.list_prod (h : ∀ x ∈ l, MatSmall a (A x)) :
    MatSmall (l.length * (a + log (Fintype.card i))) (l.map A).prod := by
  induction l with
  | nil => simp [MatSmall.one]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    refine (h.1.mul (ih h.2)).mono ?_
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm a, add_assoc]

theorem Near.list_prod (hc : 0 ≤ c)
    (h : ∀ x ∈ l, Near r (a-c) (A x) (B x)) (ha : ∀ x ∈ l, MatSmall a (A x)) :
    Near (l.length*r) (l.length * (a + log (Fintype.card i) + 2) - c)
      (l.map A).prod (l.map B).prod := by
  induction l with
  | nil => simp [Near.refl]
  | cons x l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ha
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    refine (h.1.mul_precision (ih h.2 ha.2) ha.1 ?_ hc).mono le_rfl ?_
    · refine (MatSmall.list_prod ha.2).mono ?_
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by norm_num)) (Nat.cast_nonneg _)
    · rw [add_mul, one_mul, add_comm a]; simp only [add_assoc, le_refl]

end list

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Coords
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of coordinates

`Coord m n K` is a change of coordinates (mutually inverse pair of
matrices), from `n` to `m`. For `G : Coord m n K`, `H : Coord p q K`,
`G.change H` takes a matrix from `q` to `n` and returns a matrix from
`p` to `m`.

* Composition: `Coord.comp_change`, `Coord.change_mul`.
* Constructors: `Coord.of` (check inverse with any decidable equalities),
  `perm`, `refl`, `map`, `diagonal`, `kronecker`, `blockDiagonal`, ...
* Estimates `Near.change`, `Coord.Small.comp`, ...
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)

open scoped Kronecker

variable {K L m n p q r s ι : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r] [Fintype s]

variable {a b c d : ℝ}

variable [NormedField K]

omit [Fintype m] [Fintype n] [Fintype p] [Fintype q] in
theorem MatSmall.kronecker {A : Matrix m n K} {B : Matrix p q K}
    (h : MatSmall a A) (h' : MatSmall b B) :
    MatSmall (a + b) (A ⊗ₖ B) :=
  fun i j => norm_mul_le_exp (h i.1 j.1) (h' i.2 j.2)


end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_KroneckerRank
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Rank of a Kronecker product

In tensor product bases the image of a Kronecker product is the tensor
product of the images. Over a field, the natural inclusion of this tensor
product into the ambient space is injective.
-/

section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open scoped Kronecker

/-- Matrix rank is multiplicative for Kronecker products over every field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [(A ⊗ₖ B).rank_eq_finrank_range_toLin (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, A.rank_eq_finrank_range_toLin bm bn,
    B.rank_eq_finrank_range_toLin bp bq, TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right _ _),
    Module.finrank_tensorProduct]

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_MatrixApprox_Tensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor products of approximations

* Exact rank multiplicativity.
* First-order estimates via telescoping. For both binary and finite tensor
  products, relative rank costs (normed by width) add. In the presence of
  small unrestricted-rank errors, require size bounds on one side only.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.MatrixApprox

open Matrix
open Real (exp log)
open scoped Kronecker

variable {K : Type*}

section binary

variable {m n p q : Type*}
  {A A' : Matrix m n K} {B B' : Matrix p q K}
  {r s a b e f : ℝ}

theorem kronecker_sub [Ring K] (A : Matrix m n K) (B B' : Matrix p q K) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' :=
  Matrix.ext fun _ _ => mul_sub ..

variable [Fintype m] [Fintype n] [Fintype p] [Fintype q]

namespace LowRank

variable [Field K]

theorem kronecker (h : LowRank r A) (h' : LowRank s B) :
    LowRank (r * s) (A ⊗ₖ B) := by
  rw [LowRank, rank_kronecker, Nat.cast_mul]
  exact mul_le_mul h h' (Nat.cast_nonneg _) h.nonneg

end LowRank

namespace Near

variable [NormedField K]

theorem kronecker_left_of_rank (h : Near s f B B') (hA : MatSmall a A) (kA : LowRank r A) :
    Near (r * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') := by
  obtain ⟨X, hX, g⟩ := h
  exact ⟨_, kA.kronecker hX, by simpa only [kronecker_sub] using hA.kronecker g⟩

theorem kronecker_left (h : Near s f B B') (hA : MatSmall a A) :
    Near (Fintype.card n * s) (a + f) (A ⊗ₖ B) (A ⊗ₖ B') :=
  h.kronecker_left_of_rank hA (LowRank.width A)

end Near
end binary

/-! ## Supplement: lossless ultrametric estimates -/

end OAI.NumberTheory.Transcendence.MatrixApprox
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

theorem Plays.contract {i j : S} {x y}
    (h : Plays A i x j y)
    {U : Type} (R : Matrix ((S × Y) × M) U ℂ) (u : U) :
    ∑ v : Y' × M', x v * (layout A * R) ((i,v.1),v.2) u =
      ∑ b, ∑ m, y (b,m) * R ((j,b),m) u := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Prod.mk.eta,
    ← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem sector_inj (i : s.I) : Function.Injective (d.sector i) :=
  fun _ _ e => (Prod.mk.inj (d.inj e)).2

/-! ## Decoding reduces to selected sectors -/

theorem decode (i : s.I) (w : s.XGrid) (t : s.YGrid) (z : s.ZGrid) (v : s.YGrid)
    {U : Type} (T : Matrix ((S × Y') × M') U ℂ) (u : U) :
    (d.extraction.c.kronecker d.extraction.b * T) ((i,w,t), z,v) u =
      ∑ j, d.weight i w j *
        ∑ m : Y' × M',
          ev₂ d.y' d.m' (s.node t) (Sum.elim (s.zNode z) (s.node v)) m *
          T ((d.sector i j,m.1),m.2) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [extraction, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.of_apply]
  symm
  refine Fintype.sum_of_injective (d.sector i) (d.sector_inj i) _ _ ?_ ?_
  · intro k hk
    simp [Function.extend_apply' _ _ _ (show ¬∃ j, d.sector i j = k from hk)]
  · intro j
    simp only [(d.sector_inj i).extend_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ev₂, mul_assoc]

/-! ## Reading at one sample -/

theorem play (i : s.I) (j : d.J) (r : s.H → ℂ) (p : s.B → ℂ) (l : s.H → ℂ)
    (k : s.I) (w : s.XGrid) (h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    ∑ m : Y' × M',
      ev₂ d.y' d.m' r (Sum.elim p l) m *
      (layout A * d.extraction.a.kronecker d.extraction.w)
        ((d.sector i j,m.1),m.2) ((k,w,h), x,y) =
    if i = k then
      (eval (d.sample i j) (s.pin w) *
        eval (Sum.elim (p - d.sample i j) r) (s.ask x y)) *
      eval l (s.pin h)
    else 0 := by
  rw [sector, (d.action i j r p l).contract]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, extraction, Matrix.of_apply,
    d.inj.extend_apply, ev₂]
  by_cases e : i = k
  · simp only [ite_eq_left e]
    rw [← d.memory.decode (s.ask_ok x y), ← d.states.decode (s.pin_ok h)]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [e]

/-! ## Interpolate -/

theorem at_node (i k : s.I) (w u : s.XGrid) (t : s.YGrid) (z : s.ZGrid)
    (v h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    d.extraction.act (layout A) ((i,w,t), z,v) ((k,u,h), x,y) =
    if i = k then
      (eval (s.node w) (s.pin u) *
        eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y)) *
      eval (s.node v) (s.pin h)
    else 0 := by
  rw [Restr.act, Matrix.mul_assoc, d.decode]
  simp_rw [d.play]
  by_cases e : i = k
  · obtain ⟨p,hp,h⟩ := s.response u x y z t
    simp only [ite_eq_left e, ← h]
    rw [(d.recovers i w).choose_spec.2 p hp, Finset.sum_mul]
    simp only [weight, mul_assoc]
  · simp [e]

theorem extraction_eq : d.extraction.act (layout A) = s.raw.ideal ℂ := by
  apply Matrix.ext
  rintro ⟨⟨i,w,t⟩, z,v⟩ ⟨⟨k,u,h⟩, x,y⟩
  rw [d.at_node, s.pin_eval, s.ask_eval, s.pin_eval]
  simp only [Target.ideal, raw, Target.ports, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp only [← ite_and]
  split_ifs with left right right <;> try rfl
  · obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := left
    exact (right rfl).elim
  · cases right
    exact (left ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩).elim

/-! ## Bounds on the restriction -/

theorem weight_cost (i : s.I) (w : s.XGrid) (j : d.J) :
    ‖d.weight i w j‖ ≤ exp q :=
  (Finset.single_le_sum (f := fun k => ‖d.weight i w k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (d.recovers i w).choose_spec.1

theorem c_cost : MatSmall q d.extraction.c := by
  rintro ⟨i,w,t⟩ ⟨k,m⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun j => ?_) k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_powMon_le_one _ (s.node_norm t))).trans (d.weight_cost i w j)

theorem b_cost : MatSmall 0 d.extraction.b := by
  rintro ⟨z,v⟩ m
  rw [Real.exp_zero]
  change ‖powMon _ (Sum.elim (s.zNode z) (s.node v))‖ ≤ 1
  apply norm_powMon_le_one
  rintro (i|i)
  · exact s.zNode_norm z i
  · exact s.node_norm v i

theorem a_cost (v : s.Valid) : MatSmall (s.fee q + s.fee q) d.extraction.a := by
  rintro ⟨k,m⟩ ⟨i,w,h⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun ij => ?_) k
  split
  · exact norm_mul_le_exp
      (v.base_cost d.sufficient w (d.size _ _))
      (d.states.norm_encode (v.pin_cost d.sufficient h) m)
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem w_cost (v : s.Valid) : MatSmall (s.fee q) d.extraction.w := by
  rintro m ⟨x,y⟩
  exact d.memory.norm_encode (v.ask_cost d.sufficient x y) m

open Fintype (card)

private theorem log_format (hq : 0 ≤ q)
    (hs : (card S : ℝ) ≤ exp q) (hy : (card Y : ℝ) ≤ exp q) (hm : (card M : ℝ) ≤ exp q) :
    Real.log (card ((S × Y) × M)) ≤ q + q + q := by
  rcases (Nat.cast_nonneg (α := ℝ) (card ((S × Y) × M))).eq_or_lt with e|p
  · rw [← e, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp p, Real.exp_add, Real.exp_add,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr

theorem stable (v : s.Valid)
    {T : Matrix ((S × Y') × M') ((S × Y) × M) ℂ}
    (he : MatSmall (-s.threshold q) (layout A - T)) :
    MatSmall (-(s.R^100 * s.L)) (d.extraction.act T - s.raw.ideal ℂ) := by
  rw [← d.extraction_eq, Restr.act, Restr.act, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← neg_sub (layout A) T]
  apply (((d.c_cost.kronecker d.b_cost).mul he.neg).mul
    ((d.a_cost v).kronecker (d.w_cost v))).mono
  have Li := log_format d.sufficient d.sectors d.stateIn d.memIn
  have Lo := log_format d.sufficient d.sectors d.stateOut d.memOut
  linarith [d.sufficient, v.fee_ge d.sufficient, v.threshold_fee d.sufficient]

include d in
theorem good (v : s.Valid) (G : Defender s.sensor)
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {r : ℝ}
    (hn : Near r (-s.threshold q) N (layout A)) :
    ¬ (s.inducedGame G).lost 0 r N := by
  intro h
  obtain ⟨T,hT,he⟩ := h.near hn.symm (show 0 + r ≤ r by simp)
  apply Idle.good s.Extra (s := s.raw) G (M := d.extraction.act T)
  · exact (s.inducedGame G).restrict d.extraction hT
  · exact d.stable v he

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Compiler_Core_Pack
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.act_zero _root_.OAI.NumberTheory.Transcendence.Tensor.Sensor.Restr.id_act
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Terminal packing by degeneration

Given a terminal expansion, cover the sector points by planes, and
choose lifts to plane coordinates consistently within each sector-point
fiber. Each plane gets a standard interpolation grid. We cannot pay the
grid cardinality factor in horizontal mass without somehow packing. But it may be
impossible to choose a grid that physically contains the sector points!
Our solution:

* Borrow k^d permanent idle copies (one small grid of plane coordinates).
* Use these to split each sector point into a tiny grid in plane
  coordinates. Perturb the plane kernel accordingly; we only have to
  pack this perturbed gate since it tends to the desired one.
* Interpolate between the tiny and standard grids, allowing degree
  padding by the degree of the kernel.
* Thus make one cell per plane and standard-grid point on it.
  The horizontal only carries a sector (and remaining copies), and
  the slants only state letters other than sector. The vertical carries
  the terminal tag.

No size estimates on the planes, kernels, or interpolants are needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor MvPolynomial Grid PolyAction
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix

/-! ## Cell lemma -/

theorem wired_cell {p : Ports}
    {P U V : Type} [Fintype P] [Fintype U] [Fintype V]
    (ok : P → Prop) [DecidablePred ok]
    (ai : p.A → P) (ci : p.C → P) (ax : p.A → U) (cy : p.C → U)
    (α : p.A → ℂ) (β : p.C → ℂ)
    (D : P → P → V → ℂ)
    (E : p.B → p.W → U → U → V → ℂ)
    {T : Gate p ℂ}
    (h : ∀ c b a w, T (c,b) (a,w) =
      if ok (ai a) ∧ ok (ci c) then
        ∑ v, α a * β c * D (ai a) (ci c) v * E b w (ax a) (cy c) v
      else 0) :
    IsCell ⟨Subtype ok, U, V⟩ T := by
  let A (a) (i : Subtype ok) (x) :=
    if ha : ok (ai a) then
      if (⟨ai a,ha⟩ : Subtype ok) = i then
        if ax a = x then α a else 0
      else 0
    else 0
  let C (c) (j : Subtype ok) (y) :=
    if hc : ok (ci c) then
      if (⟨ci c,hc⟩ : Subtype ok) = j then
        if cy c = y then β c else 0
      else 0
    else 0
  refine ⟨A, C, fun i j => D i.val j.val, E, fun c b a w => ?_⟩
  rw [h]
  by_cases ha : ok (ai a)
  · by_cases hc : ok (ci c)
    · rw [ite_eq_left ⟨ha,hc⟩]
      simp only [C, dite_eq_left hc, mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, if_true]
      simp only [A, dite_eq_left ha, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, if_true]
    · simp [C, hc]
  · simp [A, ha]

/-! ## The grid interpolation identity -/

namespace Tiny

variable {d k n : ℕ}

theorem shift_zero (z : Fin d → ℂ) (a : Point d k) : shift z 0 a = z := by
  funext b; simp [shift, axis]

theorem cont_shift (z : Fin d → ℂ) (a : Point d k) :
    Continuous (fun ε => shift z ε a) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

theorem pack {ε : ℂ} (hε : ε ≠ 0) (z : Fin d → ℂ) (x : ℂ)
    (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree ≤ n) (a b : Point d k) :
    ∑ m : Point d (k+n), left z ε a m * right z ε b m * x * eval (coord m) p =
      if b = a then x * eval (shift z ε b) p else 0 := by
  have hs i : Function.Injective (@std d (k+n) i) := by
    intro u v h
    apply Fin.ext
    unfold std at h
    exact_mod_cast h
  have ht i : Function.Injective (@axis d k z ε i) := by
    intro u v h
    apply Fin.ext
    unfold axis at h
    have e := mul_left_cancel₀ hε (add_left_cancel h)
    exact_mod_cast e
  let f := mvL (axis z ε) a
  have hd i : degreeOf i (f * p) < card (Fin (k+n)) := by
    have hi : degreeOf i f < k := by
      simpa using degreeOf_mvL (axis z ε) a i
    rw [Fintype.card_fin]
    exact (degreeOf_mul_le ..).trans_lt
      (Nat.add_lt_add_of_lt_of_le hi ((degreeOf_le_totalDegree ..).trans hp))
  calc
    _ = x * eval (shift z ε b) (f*p) := by
      rw [← eval_mvL_interp hs hd, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [left, right, f, map_mul]
      unfold coord
      ring
    _ = _ := by
      have e : eval (shift z ε b) f = if b = a then 1 else 0 := eval_mvL_grid a ht b
      rw [map_mul, e]
      split <;> simp

end Tiny

/-! ## Planar model -/

variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}

omit [Fintype M] [Fintype M'] in
theorem Terminal.plan (h : s.Terminal E) : Nonempty (Plan s E) := by
  obtain ⟨n,hn,hk⟩ := h.kernel
  obtain ⟨d,hd,_,hg,G,hG,hc,L,c,hl⟩ := h.planes
  have lift (w : Set.range W) : ∃ g z, w.val = L g *ᵥ z + c g := by
    rcases w with ⟨_,i,rfl⟩
    exact hl i
  choose group pos spec using lift
  let a : S → Set.range W := fun i => ⟨W i,i,rfl⟩
  exact ⟨{
    terminal := h
    n := n
    hn := hn
    d := d
    hd := hd
    G := G
    hg := (mul_le_mul_of_nonneg_right hc (by positivity)).trans hg
    group := fun i => group (a i)
    pos := fun i => pos (a i)
    consistent := fun t i j ne => by
      have eq : a i = a j := Subtype.ext (E.respect t i j ne)
      exact ⟨congrArg group eq, congrArg pos eq⟩
    poly := fun g t u v => bind₁ (affine (L g) (c g)) (E.ker t u v)
    deg := fun _ t u v => (totalDegree_bind₁_affine_le ..).trans (hk t u v)
    center := fun i t u v => by
      have e : W i = fun j => eval (pos (a i)) (affine (L (group (a i))) (c (group (a i))) j) :=
        (spec (a i)).trans (funext fun j => (eval_affine ..).symm)
      rw [e]
      exact eval₂Hom_bind₁ (.id ℂ) _ _ _
  }⟩

namespace Plan

variable (p : Plan s E)

theorem perturbed_zero :
    p.perturbed 0 =
      Idle.inflate s.Extra (p := ⟨S × Y, M, S × Y', M'⟩) (layout E.mat) := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply, Tiny.shift_zero, p.center, Idle.inflate, Idle.ports,
    stack_apply, portsOf]
  rfl

theorem continuous : Continuous p.perturbed := by
  apply continuous_matrix
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply]
  by_cases e : b = a
  · simp only [ite_eq_left e]
    exact continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_eval _).comp (Tiny.cont_shift _ _))
  · simp only [ite_eq_right e]
    exact continuous_const

/-! ## Cells -/

theorem isCell (ε : ℂ) (l : p.Index) : IsCell (p.shape l) (p.cell ε l) := by
  refine wired_cell (p := s.portsOf E) (U := Y ⊕ Y')
    (fun i : p.Wire => p.group i.2 = l.1)
    (fun a => ((p.idle a.1).1,a.2.1))
    (fun b => ((p.idle b.1).1,b.2.1))
    (fun a => .inl a.2.2) (fun b => .inr b.2.2)
    (fun a => Tiny.left (p.pos a.2.1) ε (p.idle a.1).2 l.2)
    (fun b => Tiny.right (p.pos b.2.1) ε (p.idle b.1).2 l.2)
    p.wireCoeff
    (fun w' w x y t =>
      Sum.elim (fun a => Sum.elim (fun _ => 0)
        (fun b => eval (Tiny.coord l.2) (p.poly l.1 t (b,w') (a,w))) y)
        (fun _ => 0) x) ?_
  rintro ⟨b,i,y'⟩ w' ⟨a,j,y⟩ w
  simp only [cell, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.ite_sum_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : E.aux t i j = 0
  · simp [wireCoeff, e]
  obtain ⟨eg,ez⟩ := p.consistent t i j e
  simp only [← eg, and_self, ← ez]
  split
  · rename_i eq; rw [eq]
  · rfl

theorem sum_cells {ε : ℂ} (hε : ε ≠ 0) : ∑ l, p.cell ε l = p.perturbed ε := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [cell, perturbed, Matrix.of_apply, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, if_true]
  rw [Finset.sum_comm, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Tiny.pack hε _ _ _ (p.deg ..)]
  simp only [wireCoeff, ite_mul, zero_mul, ← ite_and]
  apply if_congr _ rfl rfl
  exact ⟨fun e => p.idle.injective (Prod.ext e.2 e.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩

/-! ## Accounting -/

omit [Fintype M] [Fintype M'] in
include p in
theorem slant :
    (card (Y ⊕ Y') : ℝ) ≤ 2 * exp s.Λ * (s.k : ℝ)^s.h := by
  rw [Fintype.card_sum, Nat.cast_add]
  linarith [p.terminal.slopeIn, p.terminal.slopeOut]

omit [Fintype M] [Fintype M'] in
theorem wire_sum :
    ∑ l, (card (p.shape l).P : ℝ) =
      ((s.k : ℝ) + p.n)^p.d * ((s.k : ℝ)^(s.b - p.d) * card S) := by
  have h : ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = card p.Wire := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun w : p.Wire => p.group w.2))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ _ : Tiny.Point p.d (s.k+p.n),
    ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = _
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Tiny.Point, Wire, Rest]

omit [Fintype M] [Fintype M'] in
theorem bounds (v : s.Valid) : CellBounds s.sensor p.shape where
  count := by
    simpa [Index, Tiny.Point] using v.count p.hn p.hd (by positivity) p.hg
  slant _ := p.slant.trans v.slant
  vertical _ := (v.vertical p.terminal.alphabet).1
  tag _ := (v.vertical p.terminal.alphabet).2
  mass := by
    change ∑ l, (card (p.shape l).P : ℝ) * card (Y ⊕ Y') ≤ _
    rw [← Finset.sum_mul, p.wire_sum]
    apply le_trans _ (v.mass p.hn p.hd)
    gcongr
    · exact p.terminal.sectors
    · exact p.slant

theorem seam (v : s.Valid) {ε : ℂ} (hε : ε ≠ 0) :
    Seam s.sensor (p.perturbed ε) :=
  ⟨p.Index, inferInstance, p.shape, p.cell ε,
    p.bounds v, p.isCell ε, (p.sum_cells hε).symm⟩

end Plan

theorem Terminal.lost (h : s.Terminal E) (v : s.Valid) (G : Defender s.sensor)
    {t r : ℝ} (ht : t ≤ 1) (hr : r ≤ s.budget) :
    (s.inducedGame G).lost t r (layout E.mat) := by
  obtain ⟨p⟩ := h.plan
  rw [inducedGame, Game.lost]
  erw [Idle.defeated, ← p.perturbed_zero]
  let r' : ℝ := card s.Extra * r
  have hr' : r' ≤ s.sensor.rankBudget :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans v.budget_sensor
  have c : IsClosed {ε | G.defeated t r' (p.perturbed ε)} :=
    G.toGame.isClosed_defeated.preimage p.continuous
  refine closure_minimal ?_ c (dense_compl_singleton (0 : ℂ) 0)
  exact fun ε hε => G.terminal ht hr' (p.seam v hε)

end Setup

/-! ## Compiler principle -/

theorem Principle.assemblyStep [Tensor.Sensor.SensorPrinciple] : Principle := by
  constructor
  intro s v
  obtain ⟨G⟩ := Tensor.Sensor.SensorPrinciple.defender s.sensor v.valid_sensor
  exact ⟨{
    toGame := s.inducedGame G
    terminal := fun h => h.lost v G
    good := fun d => d.good v G
  }⟩

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Carry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

namespace VecSmall

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

end VecSmall

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

variable {K : Type} [NormedField K]

lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [_root_.mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat

end GLBound

end OAI.NumberTheory.Transcendence.Mobile
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_MvPolynomial_Norm
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# ℓ¹ norm of a multivariate polynomial

* `open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm` puts the norm `∑ d, ‖coeff d p‖` on polynomials
  over a (semi)normed commutative ring.
* `MvPolynomial.l1 v r` is the ring seminorm `∑ d, v (coeff d p) * r^d` for any seminorm `v`
  on coefficients and nonnegative polyradius `r`.

Tip: when using nested polynomial rings, `set_option maxSynthPendingDepth 4` (or larger as
needed) helps avoid mysterious unification failures from nested typeclass synthesis
(polynomial types have instance parameters).
-/

section

noncomputable section

open scoped NNReal

namespace MvPolynomial

variable {σ R : Type*}

section Radius

variable (r : σ → ℝ≥0)

lemma radiusWeight_const (c : ℝ≥0) (d : σ →₀ ℕ) :
    radiusWeight (fun _ => c) d = (c : ℝ) ^ d.degree :=
  Finset.prod_pow_eq_pow_sum ..

end Radius

section Weighted

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ]
  (v : F) (r : σ → ℝ≥0)

lemma l1_apply_of_support_subset {p : MvPolynomial σ R} {s : Finset (σ →₀ ℕ)}
    (h : p.support ⊆ s) :
    l1 v r p = ∑ d ∈ s, v (coeff d p) * radiusWeight r d := by
  rw [l1_apply]
  refine Finset.sum_subset h fun d _ hd => ?_
  simp [not_not.mp (mt mem_support_iff.mpr hd)]

end Weighted

end MvPolynomial

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

namespace MvPolynomial

variable {σ R : Type*} [SeminormedCommRing R]

lemma norm_eq_l1 (p : MvPolynomial σ R) :
    ‖p‖ = l1 (SeminormedRing.toRingSeminorm R) 1 p := rfl

@[simp]
lemma norm_monomial (d : σ →₀ ℕ) (a : R) : ‖monomial d a‖ = ‖a‖ := by
  simp only [norm_eq_l1, l1_monomial, radiusWeight_one, mul_one,
    SeminormedRing.toRingSeminorm_apply]

@[simp]
lemma norm_C (a : R) : ‖(C a : MvPolynomial σ R)‖ = ‖a‖ :=
  norm_monomial 0 a

@[simp]
lemma norm_X [NormOneClass R] (i : σ) : ‖(X i : MvPolynomial σ R)‖ = 1 :=
  (norm_monomial (Finsupp.single i 1) (1 : R)).trans norm_one

end MvPolynomial

namespace OAI.NumberTheory.Transcendence.MvPolynomialNorm

open MvPolynomial

variable {σ R : Type*}

variable [SeminormedCommRing R]

scoped instance instNormOneClassMvPolynomial_solutions [NormOneClass R] : NormOneClass (MvPolynomial σ R) where
  norm_one := (norm_C (σ := σ) (1 : R)).trans norm_one

end OAI.NumberTheory.Transcendence.MvPolynomialNorm
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Graded

variable [CommSemiring R]

lemma coeff_monoEval_graded (P : (τ →₀ ℕ) → R → Prop)
    (zero : ∀ m, P m 0) (one : P 0 1)
    (add : ∀ {m a b}, P m a → P m b → P m (a + b))
    (mul : ∀ {m n a b}, P m a → P n b → P (m + n) (a * b))
    {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, P (Finsupp.single i 1) (coeff n (f i)))
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) : P m (coeff n (monoEval m f)) := by
  classical
  induction m using Finsupp.induction_single_one generalizing n with
  | zero =>
    rw [monoEval_zero, coeff_one_apply]
    split
    · exact one
    · exact zero _
  | step m i ih =>
    rw [monoEval_add, monoEval_single, pow_one, coeff_mul_apply]
    exact Finset.sum_induction _ _ (fun _ _ => add) (zero _) (fun _ _ => mul (ih _) (hf _ _))

lemma coeff_affine_prop [Fintype σ] (P : R → Prop) (zero : P 0)
    {M : Matrix τ σ R} {b : τ → R} {i : τ}
    (hM : ∀ j, P (M i j)) (hb : P (b i)) (n : σ →₀ ℕ) :
    P (coeff n (affine M b i)) := by
  by_cases h : coeff n (affine M b i) = 0
  · rwa [h]
  rcases (mem_support_affine ..).mp (mem_support_iff.mpr h) with ⟨j, rfl, -⟩|⟨rfl, -⟩
  · simpa using hM j
  · simpa using hb

end Graded

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

lemma seminorm_coeff_monoEval_nonarch_le (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 0 ≤ B) {f : τ → MvPolynomial σ R}
    (hf : ∀ i n, v (coeff n (f i)) ≤ B)
    (m : τ →₀ ℕ) (n : σ →₀ ℕ) :
    v (coeff n (monoEval m f)) ≤ B ^ m.degree :=
  coeff_monoEval_graded (fun m a => v a ≤ B ^ m.degree)
    (fun _ => by rw [map_zero]; exact pow_nonneg hB _)
    (by simpa)
    (fun ha hb => (h ..).trans (max_le ha hb))
    (fun ha hb => by
      rw [map_add, pow_add]
      exact (map_mul_le_mul ..).trans (mul_le_mul ha hb (apply_nonneg ..) (pow_nonneg hB _)))
    (fun i n => by simpa using hf i n) m n

lemma seminorm_affMat_nonarch_le [Fintype σ] (h : IsNonarchimedean v) (h1 : v 1 ≤ 1)
    (hB : 1 ≤ B) {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, v (M i j) ≤ B) (hb : ∀ i, v (b i) ≤ B)
    (m : Mon τ d) (n : Mon σ d) :
    v (affMat d M b m n) ≤ B ^ d :=
  (seminorm_coeff_monoEval_nonarch_le h h1 (zero_le_one.trans hB)
    (fun i => coeff_affine_prop (v · ≤ B) (by rw [map_zero]; positivity) (hM i) (hb i))
    m.val n.val).trans (pow_le_pow_right₀ hB m.le)

open scoped NNReal

lemma l1_eq_sum_on (v : F) (r : σ → ℝ≥0) [Fintype I]
    (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    l1 v r p = ∑ i, v (coeff (idx i) p) * radiusWeight r (idx i) := by
  let e : I ↪ (σ →₀ ℕ) := ⟨idx, hi⟩
  have h : p.support ⊆ Finset.univ.map e := by
    intro m hm
    obtain ⟨i, rfl⟩ := hp m hm
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  rw [l1_apply_of_support_subset v r h, Finset.sum_map]
  rfl

lemma l1_affine (v : F) (r : σ → ℝ≥0) [Fintype σ]
    (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    l1 v r (affine M b i) = (∑ j, v (M i j) * r j) + v (b i) := by
  let idx (x : Option σ) : σ →₀ ℕ := x.elim 0 (Finsupp.single · 1)
  have hi : Function.Injective idx := by
    rintro (_|x) (_|y) h
    · rfl
    · simpa [idx] using h.symm
    · simp [idx] at h
    · exact congrArg some ((Finsupp.single_left_injective (one_ne_zero (α := ℕ))) h)
  rw [l1_eq_sum_on v r idx hi, Fintype.sum_option, add_comm]
  · simp [idx]
  · intro m hm
    rcases (mem_support_affine ..).mp hm with ⟨j, rfl, -⟩|⟨rfl, -⟩
    · exact ⟨some j, rfl⟩
    · exact ⟨none, rfl⟩

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

lemma norm_affine [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (i : τ) :
    ‖affine M b i‖ = (∑ j, ‖M i j‖) + ‖b i‖ := by
  simp [norm_eq_l1, l1_affine]

lemma norm_eq_sum_on [Fintype I] (idx : I → σ →₀ ℕ) (hi : Function.Injective idx)
    {p : MvPolynomial σ R} (hp : ∀ m ∈ p.support, m ∈ Set.range idx) :
    ‖p‖ = ∑ i, ‖coeff (idx i) p‖ := by
  rw [norm_eq_l1]
  simpa using l1_eq_sum_on (SeminormedRing.toRingSeminorm R) 1 idx hi hp

lemma norm_fromCoeffs [Finite σ] (c : Mon σ d → R) :
    ‖fromCoeffs c‖ = ∑ m, ‖c m‖ := by
  rw [norm_eq_sum_on Mon.val Mon.val_injective
    (totalDegree_le_iff_Mon.mp (totalDegree_fromCoeffs c))]
  simp_rw [← coeffVec_apply, coeffVec_fromCoeffs]

lemma sum_norm_affMat_eq [Fintype σ] (M : Matrix τ σ R) (b : τ → R) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ = ‖monoEval m.val (affine M b)‖ := by
  rw [← norm_fromCoeffs, fromCoeffs_affMat]

lemma norm_affine_le [Fintype σ] {M : Matrix τ σ R} {b : τ → R}
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (i : τ) :
    ‖affine M b i‖ ≤ (Fintype.card σ + 1 : ℝ) * B := by
  rw [norm_affine, add_mul, one_mul]
  refine add_le_add ?_ (hb i)
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hM i j)

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

lemma norm_evalVec_le (hB : 1 ≤ B) {a : σ → R} (ha : ∀ i, ‖a i‖ ≤ B) (m : Mon σ d) :
    ‖evalVec d a m‖ ≤ B ^ d :=
  (norm_monoEval_le (zero_le_one.trans hB) ha m.val).trans (pow_le_pow_right₀ hB m.le)

variable [Fintype σ] {M : Matrix τ σ R} {b : τ → R}

lemma sum_norm_affMat_le_of_affine (hB : 1 ≤ B)
    (h : ∀ i, ‖affine M b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ B ^ d := by
  rw [sum_norm_affMat_eq]
  exact norm_evalVec_le hB h m

lemma sum_norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) :
    ∑ n, ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  sum_norm_affMat_le_of_affine (one_le_mul_of_one_le_of_one_le (by simp) hB)
    (norm_affine_le hM hb) m

lemma norm_affMat_le (hB : 1 ≤ B)
    (hM : ∀ i j, ‖M i j‖ ≤ B) (hb : ∀ i, ‖b i‖ ≤ B) (m : Mon τ d) (n : Mon σ d) :
    ‖affMat d M b m n‖ ≤ ((Fintype.card σ + 1 : ℝ) * B) ^ d :=
  le_trans (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ n))
    (sum_norm_affMat_le hB hM hb m)

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Costs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.aux_form _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_aux _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.form_tag
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Instruction costs

* `Small a b`: small samples and controls (log entry bound `a`), and
  moves (bound `b`). Leads to bounds on the entire matrices
  (`Small.ops`, `OpBound.full`). We keep a charge factor for
  archimedean overhead, so this also works for height calculations.
* `Approx r p`: instructionwise near equality, with rank and precision.
  See `approx_move` and `approx`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox PolyAction
open scoped Kronecker
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {δ a b c : ℝ} {I J S U V : Type}
  {m m' : e.Machine K}

section Blocks

lemma small_z : ‖(0 : K)‖ ≤ exp a := by simpa using Real.exp_nonneg a

lemma small_blocks {A : Matrix I U K} {B : Matrix I V K}
    {C : Matrix J U K} {D : Matrix J V K}
    (ha : MatSmall a A) (hb : MatSmall a B) (hc : MatSmall a C) (hd : MatSmall a D) :
    MatSmall a (Matrix.fromBlocks A B C D) := by
  rintro (_|_) (_|_)
  · exact ha _ _
  · exact hb _ _
  · exact hc _ _
  · exact hd _ _

lemma copied_kron [DecidableEq S] (A : Matrix (I × V) (I × U) K) :
    copied A =
      ((1 : Matrix S S K) ⊗ₖ A).submatrix (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  ext; simp [copied, Matrix.one_apply, ite_mul]

variable [DecidableEq S]

lemma near_copied [Fintype S] [Fintype I] [Fintype U] [Fintype V]
    {A B : Matrix (I × V) (I × U) K}
    (h : Near a b A B) : Near (Fintype.card S * a) b (copied (S := S) A) (copied B) := by
  rw [copied_kron, copied_kron, ← zero_add b]
  exact (h.kronecker_left MatSmall.one).submatrix _ _

lemma small_routed (p : Equiv.Perm S) {A : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i)) : MatSmall a (routed p A) := by
  intro i j
  rw [routed, of_apply]
  split
  · exact h _ _ _
  · exact small_z

lemma small_sub_routed (p : Equiv.Perm S) {A B : S → Matrix V U K}
    (h : ∀ i, MatSmall a (A i - B i)) : MatSmall a (routed p A - routed p B) := by
  convert small_routed p h using 1
  all_goals try with_reducible_and_instances rfl
  ext i j; by_cases h : i.1 = p j.1 <;> simp [routed, h]

end Blocks

/-! ## Size -/

lemma fee_one : Fee K 1 := .inl rfl

lemma Fee.nonneg (h : Fee K δ) : 0 ≤ δ := by rcases h with rfl|⟨rfl,-⟩ <;> norm_num

lemma padding_ge (e : Layout) : e.ℓ ≤ e.padding := by
  unfold padding; linarith [e.one_le_s]

lemma padding_nonneg (e : Layout) : 0 ≤ e.padding :=
  le_trans (le_trans (by positivity) e.valid.ell_ge) e.padding_ge

lemma small_aff (hδ : Fee K δ) (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall (a + e.padding * δ) M) (hx : VecSmall (a + e.padding * δ) x) :
    MatSmall (e.toll a δ) (affMat e.deg M x) := by
  intro i j
  rw [toll, Real.exp_nat_mul]
  have hB := Real.one_le_exp (add_nonneg ha (mul_nonneg e.padding_nonneg hδ.nonneg))
  rcases hδ with rfl | ⟨rfl,h⟩
  · apply le_trans (norm_affMat_le hB hM hx _ _)
    conv_rhs => rw [Real.exp_add, mul_comm (exp _)]
    gcongr
    rw [mul_one]
    exact Real.add_one_le_exp _
  · rw [mul_zero (Fintype.card e.JointIdx : ℝ), add_zero]
    exact seminorm_affMat_nonarch_le (v := SeminormedRing.toRingSeminorm K)
      IsUltrametricDist.isNonarchimedean_norm (by simp) hB hM hx i j

lemma small_aff_plain (ha : 0 ≤ a)
    {M : Matrix e.JointIdx e.JointIdx K} {x}
    (hM : MatSmall a M) (hx : VecSmall a x) :
    MatSmall (e.toll a 1) (affMat e.deg M x) :=
  have h : a ≤ a + e.padding * 1 := by simpa using e.padding_nonneg
  small_aff fee_one ha (hM.mono h) (hx.mono h)

lemma small_register (ha : 0 ≤ a) {M : Matrix e.B e.B K} (hM : MatSmall a M) :
    MatSmall (e.toll a 1) (registerMat e M) :=
  small_aff_plain ha (small_blocks hM .zero .zero (MatSmall.one.mono ha)) VecSmall.zero

lemma Control.Small.mono {ctl : e.Control K} (h : ctl.Small a) (ha : a ≤ b) :
    ctl.Small b :=
  ⟨fun _ _ => (h.speed _ _).mono ha, h.pen.mono ha⟩

/-! ## Perturbations -/

namespace Machine

variable {r p r' p' : ℝ}

lemma Approx.trans (h : Approx r p m m') {m''} (h' : Approx r' p' m' m'')
    {r'' p''} (hr : r + r' ≤ r'') (hp : p'' + 1 ≤ p) (hp' : p'' + 1 ≤ p') :
    Approx r'' p'' m m'' :=
  fun i => ((h i).trans (h' i)).mono hr (by
    rw [← max_add_add_right]; apply max_le <;> linarith)

end Machine

lemma dust_nonneg (e : Layout) : 0 ≤ e.dust := by
  unfold dust Config.rankRatio; positivity

lemma dust_eq (e : Layout) :
    e.dust = Fintype.card e.Slot * (e.moveRank e.B e.J) := by
  rw [dust, Config.moveRank]
  change _ = _ * (_ * (Fintype.card (e.J × e.MonIdx) : ℝ))
  simp only [Fintype.card_prod, Nat.cast_mul]
  ring

namespace Machine
variable {p : ℝ}

lemma approx_of_shift
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i))
    (hs : ∀ s v, MatSmall (-p) (shiftMat (signed v (m.η s)) - shiftMat (signed v (m'.η s)))) :
    Approx e.dust p m m' := by
  cases m; cases m'
  dsimp only at hl hh hr hc
  subst_vars
  intro o
  cases o with
  | step =>
    rw [op, op, dust_eq]
    exact near_copied (hm _ _)
  | write => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | scan => exact (Near.refl _ _).mono e.dust_nonneg le_rfl
  | pulse =>
    rw [op, op]
    refine (small_sub_routed _ ?_).near.mono e.dust_nonneg le_rfl
    exact fun _ => hs _ _

lemma approx_move
    (hl : m.tagLabel = m'.tagLabel) (hh : m.handle = m'.handle)
    (hr : m.r = m'.r) (hc : m.ctl = m'.ctl) (he : m.η = m'.η)
    (hm : ∀ v i, Near (e.moveRank e.B e.J) (-p) (m.move v i) (m'.move v i)) :
    Approx e.dust p m m' :=
  approx_of_shift hl hh hr hc hm fun s v => by rw [he, sub_self]; exact MatSmall.zero

end Machine

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Ideal
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.deg_pos _root_.OAI.NumberTheory.Transcendence.Mobile.Layout.k_pos _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Ideal execution

In this file we execute the entire mobile recipe on the nose with
ideal path transportation. Read speeds are dialed by an inverse to
the system of transported readers. We work sector-by-sector with
correct guesses, using play of evaluation vectors. The result is
in the format needed to give demonstrations in the compiler, up
to endpoint projections for degree purposes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open Real (exp log)
open MatrixApprox
open Compiler (Plays)

variable {e : Layout}

namespace Paths
variable {w : e.WorldData} (f : Paths w)

lemma exists_simulated (hw : w.Valid) {u} (h : w.GoodAt u) :
    ∃ f : Paths w, f.Simulated u := by
  obtain ⟨T, p, bt, ⟨L, bl, hl⟩, ht, ho, hr⟩ := h
  refine ⟨⟨T, p, L, bt, bl, hl, ht, hw⟩, ?_⟩
  rintro (_ | _) a
  · exact ho a
  · exact hr a

variable (M : Matrix e.B e.B ℂ)

lemma bound_speed {r} (hr : 0 ≤ r) (hm : MatSmall r M) (b a) :
    VecSmall (r + 2 * e.s) ((f.dial M).speed b a) := by
  have hmem : MatSmall r (memoryGain M b) := by
    cases b
    · rintro (i | i)
      · exact hm i
      · exact (MatSmall.one.neg.mono hr) i
    · rintro (i | i)
      · exact hm.neg i
      · exact MatSmall.zero i
  have hp : MatSmall (r + 2 * e.s) (memoryGain M b * f.L) :=
    (hmem.mul f.bound_L).mono (by linarith [e.log_cardB])
  intro i
  rw [dial, norm_div, Complex.norm_natCast]
  exact le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast NeZero.one_le ..)) (hp i a)

end Paths

/-! ## Mixing and masking samples

We may use only a subset of samples as the output of an amplification step.
It is convenient to zero the columns outside that subset.
-/

lemma mul_mask (A : e.FullMat ℂ) (T : Finset e.SampleIdx) (i j) :
    (A * mask T) i j = if j.1.1.tag ∈ T then A i j else 0 := by
  simp [mask, mul_ite]

lemma mask_univ : mask (Finset.univ : Finset e.SampleIdx) = 1 := by
  ext; simp [mask, diagonal_apply, Matrix.one_apply]

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Endpoint
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Joint to rectangular endpoint degrees

This is the only change of gate format in the mobile obstruction.
We switch to separated degrees because the compiler strategy allows
independent port actions (and not general actions involving the memory).
Our gauge actions descend, in the appropriate direction, to the separated
degrees.

We use the convenience predicate `Down` on *joint* matrices. It senses
the Strategy applied to the formatted gate (passing to rectangular
degrees, transposing, and placing the memory).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open scoped Kronecker
open PolyAction Rect
open Real (exp)
open MumfordTate.L (layout)
open Compiler MatrixApprox Tensor.Sensor

variable (e : Layout)

variable (R : Type) [CommRing R]

variable {e R}

lemma formatted_add (A B : e.FullMat R) :
    formatted (A+B) = formatted A + formatted B := by
  unfold formatted rectified
  rw [Matrix.mul_add, Matrix.add_mul]
  rfl

variable {K : Type} {r a : ℝ}

lemma formatted_rank [Field K] {A : e.FullMat K}
    (h : LowRank r A) : LowRank r (formatted A) :=
  (((h.mul_left _).mul_right _).transpose.submatrix _ _)

/-! ## Endpoint transformations -/

/-! ## Defeat predicate -/

section

variable [Field K] [CharZero K] {G : Strategy e.setup} {t : ℝ} {A : e.FullMat K}

lemma Down.mono (h : Down G t r A) {t' r'} (ht : t' ≤ t) (hr : r' ≤ r) : Down G t' r' A :=
  Game.lost.mono h ht hr

lemma Down.add_rank (h : Down G t r A) {X d r'} (hx : LowRank d X) (hr : r' + d ≤ r) :
    Down G t r' (A + X) := by
  rw [Down, formatted_add]
  exact Game.lost.add_rank h (formatted_rank hx) hr

end

variable [NormedField K] [CharZero K] {G : Strategy e.setup} {t p : ℝ} {A B : e.FullMat K}

lemma Down.close (h : Down G t r A) (p) : CloseDown G t r p A :=
  ⟨_, h, by rw [sub_self]; exact MatSmall.zero⟩

lemma Down.near (h : Down G t r A) {d r'} (hn : Near d (-p) A B) (hr : r' + d ≤ r) :
    CloseDown G t r' p B := by
  obtain ⟨C,hc,hca⟩ := hn.symm.corrected
  exact ⟨C, by simpa using h.add_rank hca hr, hc⟩

lemma CloseDown.near (h : CloseDown G t r p A) {d q r' p'}
    (hn : Near d (-q) A B) (hr : r' + d ≤ r)
    (hp : p' + 1 ≤ p) (hq : p' + 1 ≤ q) :
    CloseDown G t r' p' B := by
  obtain ⟨_,hc,ha⟩ := h
  exact hc.near ((ha.near.symm.trans hn).mono (zero_add _).le
    (by rw [← le_sub_iff_add_le, max_le_iff]; constructor <;> linarith)) hr

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Trail
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Trails

If a machine has bounded instructions and we want to come close to a
down gate, we can perturb the instructions through several machines,
possibly changing gauges a few times, and end with a machine that
has an *exactly* down gate. `Trail` is the operational form of the
conclusion: there's a set of nearby instructions ending with a
down gate.

Other operations (mixers in the resampling procedure) are done at
the whole gate level.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} {K : Type} [NormedField K]
  {m m' : e.Machine K} {a r p R t r' p' : ℝ} {G : Strategy e.setup}

lemma gas_nonneg (ha : 0 ≤ a) : 0 ≤ e.gas a := by
  have : 0 ≤ e.bits := Real.log_natCast_nonneg _
  unfold gas
  positivity

lemma near_full {ops : e.Inst → e.FullMat K}
    (hm : m.OpBound a) (ha : 0 ≤ a)
    (hn : ∀ i, Near r (-p) (m.op i) (ops i))
    (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near (e.recipe.length*r) (-p') m.full (e.recipe.map ops).prod := by
  have hp₀ : 0 ≤ p := le_trans (add_nonneg hpr (gas_nonneg ha)) hp
  refine (Near.list_prod hp₀ (fun i _ => (hn i).mono le_rfl (by linarith))
    (fun i _ => hm i)).mono le_rfl ?_
  change e.gas a - p ≤ _
  linarith

lemma Machine.Approx.full (h : Approx r p m m') (hm : m.OpBound a) (ha : 0 ≤ a)
    (hr : e.recipe.length*r ≤ r') (hpr : 0 ≤ p') (hp : p' + e.gas a ≤ p) :
    Near r' (-p') m.full m'.full :=
  (near_full hm ha h hpr hp).mono hr le_rfl

variable [CharZero K]

/-! ## Whole gate operations -/

lemma near_mask {A B : e.FullMat ℂ} (h : Near r a A B) (T) :
    Near r a (A * mask T) (B * mask T) := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨_, hx.mul_right (mask T), ?_⟩
  rw [← Matrix.sub_mul, ← Matrix.sub_mul]
  intro i j
  rw [mul_mask]
  split
  · exact he _ _
  · exact small_z

/-! ## Paths and locality helpers -/

variable {w : e.WorldData} {u : w.Param → ℂ}

lemma Paths.dial_small (f : Paths w) {M} (hm : MatSmall a M) (ha : 0 ≤ a) :
    (f.dial M).Small (a + 2*e.s) :=
  ⟨f.bound_speed M ha hm, (f.valid.P_bound false).mat.mono (by linarith [e.one_le_s])⟩

lemma small_ideal (hw : w.Valid) {T : GL e.B ℤ} (hT : GLBound e.s T) (v perm) :
    MatSmall (e.toll (5*e.s) 1) (w.ideal v T perm) := by
  have h := ((hw.P_bound (!v)).mul hT.complex).mul (hw.P_bound v).inv
  have h' : GLBound (5*e.s) (w.action v T) := h.mono (by linarith [e.log_cardB])
  exact small_routed perm (fun _ => small_register (by positivity) h'.mat)

lemma Paths.move_small (f : Paths w) (v i) :
    MatSmall (e.toll (5*e.s) 1) (f.move v i) := by
  cases v
  · exact small_ideal f.valid (f.bound_T _) _ _
  · exact small_ideal f.valid (f.bound_T _).inv _ _

namespace Tray

variable (v : e.Tray)

lemma approx_ideal {f : Paths w} (hf : f.Simulated u) (M) :
    Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) (v.ideal f M) :=
  Machine.approx_move rfl rfl rfl rfl rfl hf

end Tray
end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Scale comparisons, format estimates and terminal compilation -/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable (e : Layout) [Big e]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma ell_pos : 0 < e.ℓ := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (@And.right (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@And.right (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))))) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) h)))) ((by decide +kernel))))

/-! ## Rank losses -/

omit [Big e] in
lemma chip_nonneg : 0 ≤ e.chip :=
  mul_nonneg (by positivity) e.dust_nonneg

/-! ## Precision costs at the sample scale -/

/-! ## Terminal compilation -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Good
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

private theorem ec12990_2713_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_2713_1_23 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_14 e ec_h0).2

private theorem ec12990_2713_1_26 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).1

private theorem ec12990_2713_1_27 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_23 e ec_h0).2

private theorem ec12990_2713_1_70 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_2713_1_49 e)

private theorem ec12990_2713_1_79 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

private theorem ec12990_2713_1_141 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_20 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2713_1_45 (ec12990_2713_1_20 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_2713_1_27 e ec_h0)

private theorem ec12990_2713_1_146 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2713_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_49 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_49 e) → @LE.le Real Real.instLE (ec12990_2713_1_49 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2713_1_49 e) ec12990_2713_1_35) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_70 e ec12990_2713_1_35 ((by decide +kernel))).2

private theorem ec12990_2713_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2713_1_179 e))) (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_2713_1_179 e)

private theorem ec12990_2713_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2713_1_179 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2713_1_192 e).1

private theorem ec12990_2713_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_189 e) → @LE.le Real Real.instLE (ec12990_2713_1_189 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2713_1_20 e) → @LE.le Real Real.instLE (ec12990_2713_1_20 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_189 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_20 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)

private theorem ec12990_2713_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_49 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2713_1_194 e) (ec12990_2713_1_49 e) (ec12990_2713_1_197 e) (ec12990_2713_1_26 e ec_h0)

private theorem ec12990_2713_1_433 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_244 e) ec12990_2713_1_177) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec12990_2713_1_244 e) ec12990_2713_1_177 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec12990_2713_1_164 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec12990_2713_1_504 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2713_1_189 e) (ec12990_2713_1_20 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2713_1_213 e).1 ((ec12990_2713_1_146 e).1 (ec12990_2713_1_367 e ec_h0)) (ec12990_2713_1_141 e ec_h0)

private theorem ec12990_2713_1_592 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_374 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2713_1_244 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_2713_1_374 e) (ec12990_2713_1_244 e) Bool.false (nat_lit 1) (nat_lit 4) (ec12990_2713_1_433 e) ((by decide +kernel))).1 (ec12990_2713_1_504 e ec_h0)

private theorem ec12990_2926_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_2926_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_1 e ec_h0).2

private theorem ec12990_2926_1_15 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_1 e ec_h0).1

private theorem ec12990_2926_1_16 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_14 e ec_h0).1

private theorem ec12990_2926_1_19 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec12990_2926_1_30 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec12990_2926_1_19 (nat_lit 64)

private theorem ec12990_2926_1_52 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_2926_1_44 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_2926_1_44 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec12990_2926_1_44

private theorem ec12990_2926_1_80 :
    @LE.le Real Real.instLE ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec12990_2926_1_107 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_29 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2926_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_29 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_29 e) → @LE.le Real Real.instLE (ec12990_2926_1_29 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_29 e) ec12990_2926_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_2926_1_29 e) ec12990_2926_1_17 ((by decide +kernel))).2

private theorem ec12990_2926_1_108 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_32 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_2926_1_26 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_32 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_32 e) → @LE.le Real Real.instLE (ec12990_2926_1_32 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_2926_1_32 e) ec12990_2926_1_26) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_2926_1_32 e) ec12990_2926_1_26 ((by decide +kernel))).2

private theorem ec12990_2926_1_131 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2926_1_127)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_2926_1_127)) ec12990_2926_1_127) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_2926_1_127

private theorem ec12990_2926_1_132 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_2926_1_127) :=
  ec12990_2926_1_131.1

private theorem ec12990_2926_1_156 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2926_1_150 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_2926_1_150 e))) (ec12990_2926_1_150 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_2926_1_150 e)

private theorem ec12990_2926_1_160 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_2926_1_150 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_2926_1_156 e).1

private theorem ec12990_2926_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LT.lt Real Real.instLT (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_153 e) → @LE.le Real Real.instLE (ec12990_2926_1_153 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_2926_1_9 e) → @LE.le Real Real.instLE (ec12990_2926_1_9 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_9 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_153 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_2926_1_9 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)

private theorem ec12990_2926_1_208 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_209 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_22 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_211 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_22 ec12990_2926_1_205 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205

private theorem ec12990_2926_1_212 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec12990_2926_1_210

private theorem ec12990_2926_1_213 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_210 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec12990_2926_1_210

private theorem ec12990_2926_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_37 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_37 (ec12990_2926_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e)

private theorem ec12990_2926_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2926_1_246 e)

private theorem ec12990_2926_1_262 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_263 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_264 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_265 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_59 ec12990_2926_1_256 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256

private theorem ec12990_2926_1_266 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec12990_2926_1_261

private theorem ec12990_2926_1_267 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec12990_2926_1_261

private theorem ec12990_2926_1_268 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec12990_2926_1_261

private theorem ec12990_2926_1_269 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec12990_2926_1_261

private theorem ec12990_2926_1_270 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec12990_2926_1_261 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec12990_2926_1_261

private theorem ec12990_2926_1_271 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec12990_2926_1_261 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec12990_2926_1_261

private theorem ec12990_2926_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_55 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_55 (ec12990_2926_1_258 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_55 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4002640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4002640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4002640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)

private theorem ec12990_2926_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_276 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_276 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2926_1_276 e)

private theorem ec12990_2926_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_2926_1_153 e) (ec12990_2926_1_9 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_2926_1_176 e).1 ((ec12990_2926_1_108 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_2926_1_159 e) (ec12990_2926_1_32 e) (ec12990_2926_1_160 e) (ec12990_2926_1_16 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (ec12990_2926_1_9 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_2926_1_14 e ec_h0).2)

private theorem ec12990_2926_1_288 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_11 ec12990_2926_1_65 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211

private theorem ec12990_2926_1_296 :
    @LE.le Real Real.instLE ec12990_2926_1_44 ec12990_2926_1_143 :=
  ec12990_2926_1_52 ec12990_2926_1_127 ec12990_2926_1_143 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_2926_1_127 ec12990_2926_1_44 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_2926_1_127 ec12990_2926_1_27 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_2926_1_143 ec12990_2926_1_127 ec12990_2926_1_131.2)

private theorem ec12990_2926_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_20 (ec12990_2926_1_206 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_243 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e)

private theorem ec12990_2926_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461944400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461944400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461944400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_115 (ec12990_2926_1_302 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)

private theorem ec12990_2926_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_304 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2926_1_304 e)

private theorem ec12990_2926_1_317 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_36 ec12990_2926_1_227 :=
  ec12990_2926_1_263 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265

private theorem ec12990_2926_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_2926_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 590295810358705651808) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 590295810358705651808) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 590295810358705651808) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_109 (ec12990_2926_1_316 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)

private theorem ec12990_2926_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_2926_1_321 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_2926_1_321 e)

private theorem ec12990_2926_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_38 ec12990_2926_1_226 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)

private theorem ec12990_2926_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) ec12990_2926_1_8 ec12990_2926_1_76 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_243 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)

private theorem ec12990_2926_1_332 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_18 ec12990_2926_1_154 :=
  ec12990_2926_1_263 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317

private theorem ec12990_2926_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_21 ec12990_2926_1_158 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e)

private theorem ec12990_2926_1_334 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 ec12990_2926_1_2 ec12990_2926_1_78 :=
  ec12990_2926_1_263 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332

private theorem ec12990_2926_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) ec12990_2926_1_12 ec12990_2926_1_66 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_277 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)

private theorem ec12990_2926_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_59 (nat_lit 1)) :=
  ec12990_2926_1_262 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec12990_2926_1_334

private theorem ec12990_2926_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e)) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_55 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_274 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2926_1_335 e)

private theorem ec12990_2926_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_102 (ec12990_2926_1_298 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)

private theorem ec12990_2926_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_96 (ec12990_2926_1_299 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)

private theorem ec12990_2926_1_340 :
    @LT.lt Real Real.instLT ec12990_2926_1_144 ec12990_2926_1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec12990_2926_1_22 ec12990_2926_1_205 (Nat.add ec12990_2926_1_74 ec12990_2926_1_60) ec12990_2926_1_144 ec12990_2926_1_45 (Nat.mul (nat_lit 10) ec12990_2926_1_58) (Nat.mul (nat_lit 7) ec12990_2926_1_33) (ec12990_2926_1_212 ec12990_2926_1_138 ec12990_2926_1_58 (nat_lit 10) (ec12990_2926_1_208 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211)) (ec12990_2926_1_213 ec12990_2926_1_27 ec12990_2926_1_33 (nat_lit 7) (ec12990_2926_1_209 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2926_1_288)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec12990_2926_1_210 ec12990_2926_1_145 ec12990_2926_1_41 ec12990_2926_1_74 ec12990_2926_1_60 (ec12990_2926_1_213 ec12990_2926_1_138 ec12990_2926_1_57 (nat_lit 100) (ec12990_2926_1_209 ec12990_2926_1_11 ec12990_2926_1_138 ec12990_2926_1_65 ec12990_2926_1_211)) (ec12990_2926_1_212 ec12990_2926_1_27 ec12990_2926_1_40 (nat_lit 70) (ec12990_2926_1_208 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec12990_2926_1_288)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec12990_2926_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_83 (ec12990_2926_1_295 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)

private theorem ec12990_2926_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_87 (ec12990_2926_1_294 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)

private theorem ec12990_2926_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_77 (ec12990_2926_1_290 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e)

private theorem ec12990_2926_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_68 (ec12990_2926_1_285 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)

private theorem ec12990_2926_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_51 (ec12990_2926_1_275 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e)

private theorem ec12990_2926_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_54 (ec12990_2926_1_259 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e)

private theorem ec12990_2926_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (ec12990_2926_1_9 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 ec12990_2926_1_54) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_320 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e)

private theorem ec12990_2926_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_34 (ec12990_2926_1_257 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e)

private theorem ec12990_2926_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_39 (ec12990_2926_1_251 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e)

private theorem ec12990_2926_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e)) (ec12990_2926_1_29 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_109 ec12990_2926_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_320 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e)

private theorem ec12990_2926_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_23 (ec12990_2926_1_223 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)

private theorem ec12990_2926_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_25 (ec12990_2926_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)

private theorem ec12990_2926_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) ec12990_2926_1_4 ec12990_2926_1_67 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_305 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)

private theorem ec12990_2926_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) ec12990_2926_1_13 ec12990_2926_1_71 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_319 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e)

private theorem ec12990_2926_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e)) ec12990_2926_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_2926_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_306 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461944400)) (ec12990_2926_1_353 e)

private theorem ec12990_2926_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_222 ec12990_2926_1_157) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_222 ec12990_2926_1_157 Bool.true Bool.true (ec12990_2926_1_315 e ec12990_2926_1_145 ec12990_2926_1_41 ec12990_2926_1_181 ec12990_2926_1_135 (ec12990_2926_1_309 e ec12990_2926_1_138 ec12990_2926_1_174 (nat_lit 100) (ec12990_2926_1_307 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e))) (ec12990_2926_1_312 e ec12990_2926_1_27 ec12990_2926_1_126 (nat_lit 70) (ec12990_2926_1_355 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2) (ec12990_2926_1_314 e ec12990_2926_1_141 Bool.true (nat_lit 5534023222112865484729) (ec12990_2926_1_315 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_126 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2926_1_304 e)) (ec12990_2926_1_355 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec12990_2926_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_225 ec12990_2926_1_235) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_327 e ec12990_2926_1_225 ec12990_2926_1_235 Bool.false Bool.false (ec12990_2926_1_324 e ec12990_2926_1_219 Bool.false (nat_lit 7) (ec12990_2926_1_323 e ec12990_2926_1_130 (ec12990_2926_1_29 e) ec12990_2926_1_148 ec12990_2926_1_165 (ec12990_2926_1_318 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)) (ec12990_2926_1_350 e) (ec12990_2926_1_15 e ec_h0))) (ec12990_2926_1_323 e (ec12990_2926_1_192 e) (ec12990_2926_1_9 e) ec12990_2926_1_179 ec12990_2926_1_172 (ec12990_2926_1_318 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)) (ec12990_2926_1_347 e) (@OAI.NumberTheory.Transcendence.Mobile.Layout.s_le_ell e ec_h0))

private theorem ec12990_2926_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_252 ec12990_2926_1_289) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_252 ec12990_2926_1_289 Bool.true Bool.false (ec12990_2926_1_356 e)

private theorem ec12990_2926_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2926_1_194 (ec12990_2926_1_164 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4002640) ec12990_2926_1_55 (ec12990_2926_1_258 e) (Nat.add ec12990_2926_1_228 ec12990_2926_1_221) ec12990_2926_1_194 (ec12990_2926_1_164 e) (Nat.add ec12990_2926_1_84 ec12990_2926_1_113) (ec12990_2926_1_63 ec12990_2926_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2926_1_276 e) ec12990_2926_1_47 ec12990_2926_1_151 ec12990_2926_1_84 ec12990_2926_1_113 (ec12990_2926_1_274 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)) (ec12990_2926_1_280 e ec12990_2926_1_138 ec12990_2926_1_103 (nat_lit 64) (ec12990_2926_1_274 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e)))) (ec12990_2926_1_272 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)) (nat_lit 9) ((by decide +kernel)) (ec12990_2926_1_284 e ec12990_2926_1_228 ec12990_2926_1_221 Bool.true Bool.true (ec12990_2926_1_284 e ec12990_2926_1_118 ec12990_2926_1_203 Bool.false Bool.true (ec12990_2926_1_281 e ec12990_2926_1_99 Bool.false (nat_lit 9) (ec12990_2926_1_279 e ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_88 (nat_lit 0) (ec12990_2926_1_272 e ec12990_2926_1_12 ec12990_2926_1_47 ec12990_2926_1_66 (ec12990_2926_1_333 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_2926_1_276 e)) ec12990_2926_1_80)) (ec12990_2926_1_281 e ec12990_2926_1_187 Bool.true (nat_lit 63) (ec12990_2926_1_282 e ec12990_2926_1_144 ec12990_2926_1_45 ec12990_2926_1_112 ec12990_2926_1_93 (ec12990_2926_1_278 e ec12990_2926_1_138 ec12990_2926_1_101 (nat_lit 10) (ec12990_2926_1_272 e ec12990_2926_1_21 ec12990_2926_1_138 ec12990_2926_1_158 (ec12990_2926_1_329 e))) (ec12990_2926_1_280 e ec12990_2926_1_27 ec12990_2926_1_72 (nat_lit 7) (ec12990_2926_1_337 e)) ec12990_2926_1_340))) (ec12990_2926_1_284 e ec12990_2926_1_200 ec12990_2926_1_105 Bool.false Bool.true (ec12990_2926_1_281 e ec12990_2926_1_185 Bool.false (nat_lit 9) (ec12990_2926_1_279 e ec12990_2926_1_46 (ec12990_2926_1_164 e) ec12990_2926_1_95 ec12990_2926_1_116 (ec12990_2926_1_278 e ec12990_2926_1_27 ec12990_2926_1_70 (nat_lit 100000) (ec12990_2926_1_272 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4002640)) (ec12990_2926_1_335 e))) (ec12990_2926_1_274 e ec12990_2926_1_38 (ec12990_2926_1_164 e) ec12990_2926_1_226 (ec12990_2926_1_273 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec12990_2926_1_37 (ec12990_2926_1_233 e) (Nat.add ec12990_2926_1_177 ec12990_2926_1_171) ec12990_2926_1_46 (ec12990_2926_1_164 e) (Nat.mul (nat_lit 100000) ec12990_2926_1_53) (ec12990_2926_1_43 ec12990_2926_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2926_1_246 e) ec12990_2926_1_27 ec12990_2926_1_53 (nat_lit 100000) (ec12990_2926_1_241 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2926_1_331 e))) (ec12990_2926_1_240 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_2926_1_246 e) ec12990_2926_1_177 ec12990_2926_1_171 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_2926_1_246 e) ec12990_2926_1_166 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_2926_1_246 e) ec12990_2926_1_44 (ec12990_2926_1_42 e) ec12990_2926_1_73 ec12990_2926_1_94 (ec12990_2926_1_247 e ec12990_2926_1_27 ec12990_2926_1_56 (nat_lit 100) (ec12990_2926_1_240 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_2926_1_331 e))) (ec12990_2926_1_241 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e)) (ec12990_2926_1_52 ec12990_2926_1_143 (ec12990_2926_1_42 e) ec12990_2926_1_296 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_2926_1_130 (ec12990_2926_1_29 e) (ec12990_2926_1_15 e ec_h0) ec12990_2926_1_132)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2926_1_246 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_2926_1_42 e)) (ec12990_2926_1_164 e) ec12990_2926_1_98 ec12990_2926_1_69 (ec12990_2926_1_247 e (ec12990_2926_1_42 e) ec12990_2926_1_82 (nat_lit 1000) (ec12990_2926_1_240 e ec12990_2926_1_20 (ec12990_2926_1_42 e) (ec12990_2926_1_206 e) (ec12990_2926_1_244 e))) (ec12990_2926_1_241 e ec12990_2926_1_8 (ec12990_2926_1_164 e) ec12990_2926_1_76 (ec12990_2926_1_297 e)) (ec12990_2926_1_107 e).2.1))))) (ec12990_2926_1_281 e ec12990_2926_1_85 Bool.true (nat_lit 999551) (ec12990_2926_1_282 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2926_1_276 e)) (ec12990_2926_1_337 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec12990_2926_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2926_1_150 e) ec12990_2926_1_50 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec12990_2926_1_150 e) ec12990_2926_1_50) (ec12990_2926_1_164 e) ec12990_2926_1_194 (ec12990_2926_1_30 (ec12990_2926_1_150 e) ec12990_2926_1_27 ((ec12990_2926_1_107 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_130 (ec12990_2926_1_29 e) ec12990_2926_1_132 (ec12990_2926_1_15 e ec_h0)))) (ec12990_2926_1_359 e ec_h0)

private theorem ec12990_2926_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec12990_2926_1_50 (ec12990_2926_1_150 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec12990_2926_1_150 e) ec12990_2926_1_50 (ec12990_2926_1_360 e ec_h0)

private theorem ec12990_2926_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_234 ec12990_2926_1_255) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_234 ec12990_2926_1_255 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_2926_1_321 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_2926_1_29 e)) (ec12990_2926_1_192 e) ec12990_2926_1_169 ec12990_2926_1_178 (ec12990_2926_1_325 e (ec12990_2926_1_29 e) ec12990_2926_1_167 (nat_lit 10) (ec12990_2926_1_318 e ec12990_2926_1_39 (ec12990_2926_1_29 e) (ec12990_2926_1_251 e) (ec12990_2926_1_346 e))) (ec12990_2926_1_320 e ec12990_2926_1_68 (ec12990_2926_1_192 e) (ec12990_2926_1_285 e) (ec12990_2926_1_342 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_2926_1_192 e) (ec12990_2926_1_29 e) Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_2926_1_124 (ec12990_2926_1_29 e) Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))))) (ec12990_2926_1_326 e (ec12990_2926_1_207 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_9 e) (ec12990_2926_1_193 e)) ec12990_2926_1_196 ec12990_2926_1_218 (ec12990_2926_1_318 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2926_1_321 e) (ec12990_2926_1_9 e) (ec12990_2926_1_193 e) ec12990_2926_1_172 ec12990_2926_1_134 (ec12990_2926_1_347 e) (ec12990_2926_1_320 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec12990_2926_1_9 e) (ec12990_2926_1_193 e)))

private theorem ec12990_2926_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) ec12990_2926_1_283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_293 ec12990_2926_1_283) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_293 ec12990_2926_1_283 Bool.false Bool.true (ec12990_2926_1_362 e)

private theorem ec12990_2926_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_239 ec12990_2926_1_250) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_239 ec12990_2926_1_250 Bool.false Bool.false (ec12990_2926_1_314 e ec12990_2926_1_238 Bool.false (nat_lit 299) (ec12990_2926_1_311 e (ec12990_2926_1_168 e) (ec12990_2926_1_48 e) ec12990_2926_1_191 ec12990_2926_1_183 (ec12990_2926_1_307 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)) (ec12990_2926_1_306 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_2926_1_159 e) (ec12990_2926_1_32 e) (ec12990_2926_1_16 e ec_h0) (ec12990_2926_1_160 e)))) (ec12990_2926_1_314 e ec12990_2926_1_249 Bool.false (nat_lit 99) (ec12990_2926_1_313 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_161 e) (ec12990_2926_1_24 e)) (ec12990_2926_1_204 e) ec12990_2926_1_217 ec12990_2926_1_137 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_2926_1_304 e) (ec12990_2926_1_161 e) (ec12990_2926_1_24 e) ec12990_2926_1_152 ec12990_2926_1_163 (ec12990_2926_1_307 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)) (ec12990_2926_1_307 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e))) (ec12990_2926_1_306 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)) ((ec12990_2926_1_176 e).2.2.2.2.2.2.2.2.2.2.1 (ec12990_2926_1_287 e ec_h0))))

private theorem ec12990_2926_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_291 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_292 ec12990_2926_1_291) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_292 ec12990_2926_1_291 Bool.false Bool.true (ec12990_2926_1_364 e ec_h0)

private theorem ec12990_2926_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_140 ec12990_2926_1_147) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_328 e ec12990_2926_1_50 ec12990_2926_1_130 ec12990_2926_1_140 ec12990_2926_1_147 (ec12990_2926_1_325 e ec12990_2926_1_27 ec12990_2926_1_129 (nat_lit 18446744073709551616) (ec12990_2926_1_318 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651808)) (ec12990_2926_1_354 e))) (ec12990_2926_1_320 e ec12990_2926_1_25 ec12990_2926_1_130 (ec12990_2926_1_215 e) (ec12990_2926_1_349 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec12990_2926_1_130 ec12990_2926_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec12990_2926_1_130 ec12990_2926_1_50) ec12990_2926_1_143 ec12990_2926_1_194 (ec12990_2926_1_30 ec12990_2926_1_130 ec12990_2926_1_27 ec12990_2926_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6640) ec12990_2926_1_59 ec12990_2926_1_256 (Nat.add ec12990_2926_1_229 ec12990_2926_1_224) ec12990_2926_1_194 ec12990_2926_1_143 (Nat.add ec12990_2926_1_91 ec12990_2926_1_111) (ec12990_2926_1_64 ec12990_2926_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec12990_2926_1_261 ec12990_2926_1_47 ec12990_2926_1_151 ec12990_2926_1_91 ec12990_2926_1_111 (ec12990_2926_1_262 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332) (ec12990_2926_1_269 ec12990_2926_1_138 ec12990_2926_1_104 (nat_lit 64) (ec12990_2926_1_262 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317))) (ec12990_2926_1_264 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265) (nat_lit 9) ((by decide +kernel)) (ec12990_2926_1_268 ec12990_2926_1_229 ec12990_2926_1_224 Bool.true Bool.true (ec12990_2926_1_268 ec12990_2926_1_120 ec12990_2926_1_202 Bool.false Bool.true (ec12990_2926_1_270 ec12990_2926_1_100 Bool.false (nat_lit 9) (ec12990_2926_1_267 ec12990_2926_1_47 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_92 (nat_lit 0) (ec12990_2926_1_264 ec12990_2926_1_2 ec12990_2926_1_47 ec12990_2926_1_78 ec12990_2926_1_332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec12990_2926_1_261) ec12990_2926_1_80)) (ec12990_2926_1_270 ec12990_2926_1_186 Bool.true (nat_lit 63) (ec12990_2926_1_266 ec12990_2926_1_144 ec12990_2926_1_45 ec12990_2926_1_110 ec12990_2926_1_89 (ec12990_2926_1_271 ec12990_2926_1_138 ec12990_2926_1_97 (nat_lit 10) (ec12990_2926_1_264 ec12990_2926_1_18 ec12990_2926_1_138 ec12990_2926_1_154 ec12990_2926_1_317)) (ec12990_2926_1_269 ec12990_2926_1_27 ec12990_2926_1_79 (nat_lit 7) ec12990_2926_1_336) ec12990_2926_1_340))) (ec12990_2926_1_268 ec12990_2926_1_201 ec12990_2926_1_106 Bool.false Bool.true (ec12990_2926_1_270 ec12990_2926_1_190 Bool.false (nat_lit 9) (ec12990_2926_1_267 ec12990_2926_1_44 ec12990_2926_1_143 ec12990_2926_1_86 ec12990_2926_1_114 (ec12990_2926_1_271 ec12990_2926_1_27 ec12990_2926_1_75 (nat_lit 100) (ec12990_2926_1_264 (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec12990_2926_1_334)) (ec12990_2926_1_262 ec12990_2926_1_36 ec12990_2926_1_143 ec12990_2926_1_227 ec12990_2926_1_265) ec12990_2926_1_296)) (ec12990_2926_1_270 ec12990_2926_1_90 Bool.true (nat_lit 551) (ec12990_2926_1_266 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec12990_2926_1_261) ec12990_2926_1_336 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec12990_2926_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.mul (Nat.succ (nat_lit 7)) ec12990_2926_1_214) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_324 e ec12990_2926_1_214 Bool.true (nat_lit 7) (ec12990_2926_1_366 e)

private theorem ec12990_2926_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_133 ec12990_2926_1_199) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_315 e ec12990_2926_1_50 (ec12990_2926_1_150 e) ec12990_2926_1_133 ec12990_2926_1_199 (ec12990_2926_1_309 e ec12990_2926_1_27 ec12990_2926_1_128 (nat_lit 18446744073709551616) (ec12990_2926_1_307 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22136092888451461944400)) (ec12990_2926_1_353 e))) (ec12990_2926_1_306 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)) (ec12990_2926_1_361 e ec_h0)

private theorem ec12990_2926_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.mul (Nat.succ (nat_lit 299)) ec12990_2926_1_232) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_314 e ec12990_2926_1_232 Bool.true (nat_lit 299) (ec12990_2926_1_368 e ec_h0)

private theorem ec12990_2926_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_236 ec12990_2926_1_254) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_2926_1_310 e ec12990_2926_1_236 ec12990_2926_1_254 Bool.true Bool.false (ec12990_2926_1_369 e ec_h0)

private theorem ec12990_2926_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_252 ec12990_2926_1_289) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_358 e (ec12990_2926_1_310 e ec12990_2926_1_248 ec12990_2926_1_237 Bool.false Bool.false (ec12990_2926_1_314 e ec12990_2926_1_245 Bool.false (nat_lit 299) (ec12990_2926_1_313 e (ec12990_2926_1_150 e) (ec12990_2926_1_168 e) ec12990_2926_1_195 ec12990_2926_1_188 (ec12990_2926_1_307 e ec12990_2926_1_102 (ec12990_2926_1_150 e) (ec12990_2926_1_298 e) (ec12990_2926_1_308 e)) (ec12990_2926_1_306 e ec12990_2926_1_83 (ec12990_2926_1_168 e) (ec12990_2926_1_295 e) (ec12990_2926_1_338 e)) (ec12990_2926_1_156 e).2)) (ec12990_2926_1_314 e ec12990_2926_1_230 Bool.false (nat_lit 99) (ec12990_2926_1_313 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec12990_2926_1_48 e)) (ec12990_2926_1_161 e) ec12990_2926_1_184 ec12990_2926_1_146 (ec12990_2926_1_309 e (ec12990_2926_1_48 e) ec12990_2926_1_180 (nat_lit 3) (ec12990_2926_1_307 e ec12990_2926_1_77 (ec12990_2926_1_48 e) (ec12990_2926_1_290 e) (ec12990_2926_1_341 e))) (ec12990_2926_1_306 e ec12990_2926_1_23 (ec12990_2926_1_161 e) (ec12990_2926_1_223 e) (ec12990_2926_1_348 e)) (ec12990_2926_1_108 e).2.1)))

private theorem ec12990_2926_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) ec12990_2926_1_330 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_304 e) (Nat.add ec12990_2926_1_301 ec12990_2926_1_330) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_310 e ec12990_2926_1_301 ec12990_2926_1_330 Bool.true Bool.true (ec12990_2926_1_371 e)

private theorem ec12990_2926_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_220 ec12990_2926_1_216) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_327 e ec12990_2926_1_220 ec12990_2926_1_216 Bool.false Bool.true (ec12990_2926_1_326 e (ec12990_2926_1_193 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_2926_1_29 e)) ec12990_2926_1_139 ec12990_2926_1_173 (ec12990_2926_1_318 e ec12990_2926_1_13 (ec12990_2926_1_193 e) ec12990_2926_1_71 (ec12990_2926_1_352 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_2926_1_321 e) (ec12990_2926_1_29 e) ec12990_2926_1_165 (nat_lit 2) (ec12990_2926_1_350 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_2926_1_193 e) (ec12990_2926_1_29 e) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec12990_2926_1_125 (ec12990_2926_1_29 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))))) (ec12990_2926_1_367 e)

private theorem ec12990_2926_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_2926_1_321 e) (Nat.add ec12990_2926_1_293 ec12990_2926_1_283) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_2926_1_363 e (ec12990_2926_1_373 e)

private theorem ec12990_2926_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 22136092888451461944400) ec12990_2926_1_115 (ec12990_2926_1_302 e) (Nat.add ec12990_2926_1_301 ec12990_2926_1_330) (ec12990_2926_1_372 e (ec12990_2926_1_365 e ec_h0 (ec12990_2926_1_370 e ec_h0 (ec12990_2926_1_314 e ec12990_2926_1_253 Bool.false (nat_lit 99) (ec12990_2926_1_311 e (ec12990_2926_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_2926_1_24 e) ec12990_2926_1_149) ec12990_2926_1_142 ec12990_2926_1_231 (ec12990_2926_1_307 e ec12990_2926_1_4 (ec12990_2926_1_204 e) ec12990_2926_1_67 (ec12990_2926_1_351 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_2926_1_304 e) (ec12990_2926_1_24 e) ec12990_2926_1_149 ec12990_2926_1_162 ec12990_2926_1_182 (ec12990_2926_1_306 e ec12990_2926_1_34 (ec12990_2926_1_24 e) (ec12990_2926_1_257 e) (ec12990_2926_1_345 e)) (ec12990_2926_1_312 e ec12990_2926_1_138 ec12990_2926_1_175 (nat_lit 1) (ec12990_2926_1_306 e ec12990_2926_1_51 ec12990_2926_1_138 (ec12990_2926_1_275 e) (ec12990_2926_1_343 e)))) (ec12990_2926_1_19 (nat_lit 1) (ec12990_2926_1_198 e) (ec12990_2926_1_9 e) (ec12990_2926_1_287 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 590295810358705651808) ec12990_2926_1_109 (ec12990_2926_1_316 e) (Nat.add ec12990_2926_1_300 ec12990_2926_1_303) (ec12990_2926_1_198 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_2926_1_9 e)) (ec12990_2926_1_117 ec12990_2926_1_87) (Nat.mul (nat_lit 2) ec12990_2926_1_170) (ec12990_2926_1_320 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)) (ec12990_2926_1_325 e (ec12990_2926_1_9 e) ec12990_2926_1_170 (nat_lit 2) (ec12990_2926_1_318 e ec12990_2926_1_54 (ec12990_2926_1_9 e) (ec12990_2926_1_259 e) (ec12990_2926_1_344 e))) (nat_lit 0) ((by decide +kernel)) Bool.true (ec12990_2926_1_327 e ec12990_2926_1_300 ec12990_2926_1_303 Bool.true Bool.true (ec12990_2926_1_327 e ec12990_2926_1_260 ec12990_2926_1_286 Bool.true Bool.false (ec12990_2926_1_327 e ec12990_2926_1_242 ec12990_2926_1_155 Bool.true Bool.true (ec12990_2926_1_328 e (ec12990_2926_1_198 e) (ec12990_2926_1_207 e) ec12990_2926_1_189 ec12990_2926_1_197 (ec12990_2926_1_318 e ec12990_2926_1_87 (ec12990_2926_1_198 e) (ec12990_2926_1_294 e) (ec12990_2926_1_339 e)) (ec12990_2926_1_320 e ec12990_2926_1_96 (ec12990_2926_1_207 e) (ec12990_2926_1_299 e) (ec12990_2926_1_322 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_2926_1_207 e) (ec12990_2926_1_198 e) h)) (ec12990_2926_1_324 e ec12990_2926_1_136 Bool.true (nat_lit 147573952589676412927) (ec12990_2926_1_328 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_2926_1_27 (nat_lit 0) ec12990_2926_1_123 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_2926_1_321 e)) (ec12990_2926_1_320 e (nat_lit 1) ec12990_2926_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 590295810358705651808)) (ec12990_2926_1_354 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))) (ec12990_2926_1_357 e ec_h0)) (ec12990_2926_1_374 e))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by 
                                            exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec12990_2926_1_207 e) (ec12990_2926_1_198 e)) (ec12990_2926_1_375 e ec_h0))))

lemma ideal_bound (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota hc)⟩ le_rfl

private theorem ec12990_3722_1_1 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_3722_1_11 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_1 e ec_h0).2

private theorem ec12990_3722_1_12 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_11 e ec_h0).2

private theorem ec12990_3722_1_13 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3722_1_11 e ec_h0).1

private theorem ec12990_3722_1_51 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec12990_3722_1_39 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec12990_3722_1_39 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec12990_3722_1_39

private theorem ec12990_3722_1_110 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_22 (ec12990_3722_1_7 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_3722_1_12 e ec_h0)

private theorem ec12990_3722_1_111 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_23 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_23 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_23 e) → @LE.le Real Real.instLE (ec12990_3722_1_23 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3722_1_23 e) ec12990_3722_1_16) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_3722_1_23 e) ec12990_3722_1_16 ((by decide +kernel))).2

private theorem ec12990_3722_1_119 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_3722_1_116)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_3722_1_116)) ec12990_3722_1_116) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_3722_1_116

private theorem ec12990_3722_1_126 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3722_1_123 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_3722_1_123 e))) (ec12990_3722_1_123 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_3722_1_123 e)

private theorem ec12990_3722_1_129 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3722_1_123 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3722_1_126 e).1

private theorem ec12990_3722_1_145 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LT.lt Real Real.instLT (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)

private theorem ec12990_3722_1_150 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_121 e) → @LE.le Real Real.instLE (ec12990_3722_1_121 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3722_1_7 e) → @LE.le Real Real.instLE (ec12990_3722_1_7 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3722_1_121 e) (ec12990_3722_1_7 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_121 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3722_1_7 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3722_1_145 e).2.2.2.2

private theorem ec12990_3722_1_152 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec12990_3722_1_116) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec12990_3722_1_22)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_3722_1_116 ec12990_3722_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec12990_3722_1_172 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_30 (ec12990_3722_1_169 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_176 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_27 (ec12990_3722_1_170 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_177 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_179 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 66650212) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 66650212) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 66650212) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_30 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e)

private theorem ec12990_3722_1_180 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_181 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_27 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e)

private theorem ec12990_3722_1_182 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_26 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_183 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_175 e)

private theorem ec12990_3722_1_184 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_175 e)

private theorem ec12990_3722_1_185 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_174 e)

private theorem ec12990_3722_1_186 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_26 (ec12990_3722_1_171 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_189 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 429428010254336000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 429428010254336000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 429428010254336000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_26 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)

private theorem ec12990_3722_1_190 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_191 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_192 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_187 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_193 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_187 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_187 e)

private theorem ec12990_3722_1_195 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_25 (ec12990_3722_1_194 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_197 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_25 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_198 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_199 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26214662148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26214662148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26214662148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_25 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)

private theorem ec12990_3722_1_200 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_196 e)

private theorem ec12990_3722_1_203 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) ec12990_3722_1_22 ec12990_3722_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3722_1_22) (Nat.mul n ec12990_3722_1_58) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_196 e) ec12990_3722_1_22 ec12990_3722_1_58

private theorem ec12990_3722_1_206 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_207 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_208 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_28 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_209 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_28 (ec12990_3722_1_202 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)

private theorem ec12990_3722_1_210 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_211 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_212 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_205 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3722_1_205 e)

private theorem ec12990_3722_1_213 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3722_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_214 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_216 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_59 (ec12990_3722_1_204 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1245284) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1245284) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1245284) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_59 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e)

private theorem ec12990_3722_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_219 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_220 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3722_1_215 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_221 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3722_1_215 e)

private theorem ec12990_3722_1_222 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) ec12990_3722_1_22 ec12990_3722_1_52 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3722_1_205 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3722_1_22) (Nat.mul n ec12990_3722_1_52) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_210 e ec12990_3722_1_22 ec12990_3722_1_52

private theorem ec12990_3722_1_223 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_14 (ec12990_3722_1_161 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_180 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e)

private theorem ec12990_3722_1_224 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_21 (ec12990_3722_1_160 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_177 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e)

private theorem ec12990_3722_1_225 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_19 (ec12990_3722_1_128 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_188 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)

private theorem ec12990_3722_1_226 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_18 (ec12990_3722_1_162 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_198 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)

private theorem ec12990_3722_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) ec12990_3722_1_9 ec12990_3722_1_84 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_188 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e)

private theorem ec12990_3722_1_228 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) ec12990_3722_1_6 (ec12990_3722_1_151 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_177 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e)

private theorem ec12990_3722_1_229 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) ec12990_3722_1_3 ec12990_3722_1_68 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_180 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)

private theorem ec12990_3722_1_230 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_15 (ec12990_3722_1_166 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_206 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e)

private theorem ec12990_3722_1_231 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_29 (ec12990_3722_1_167 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e)

private theorem ec12990_3722_1_232 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) ec12990_3722_1_10 ec12990_3722_1_71 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_198 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e)

private theorem ec12990_3722_1_233 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_26 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_189 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429428010254336000)) (ec12990_3722_1_227 e)

private theorem ec12990_3722_1_234 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) ec12990_3722_1_0 ec12990_3722_1_74 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_206 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)

private theorem ec12990_3722_1_235 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_25 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_197 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec12990_3722_1_232 e)

private theorem ec12990_3722_1_236 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_17 (ec12990_3722_1_159 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e)

private theorem ec12990_3722_1_237 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e)) ec12990_3722_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3722_1_28 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_207 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec12990_3722_1_234 e)

private theorem ec12990_3722_1_238 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) ec12990_3722_1_2 (ec12990_3722_1_149 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3722_1_214 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e)

private theorem ec12990_3722_1_239 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3722_1_110 e ec_h0

private theorem ec12990_3722_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3722_1_13 e ec_h0

private theorem ec12990_3722_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 429428010254336000) ec12990_3722_1_26 (ec12990_3722_1_171 e) (Nat.add ec12990_3722_1_168 ec12990_3722_1_163) (ec12990_3722_1_192 e ec12990_3722_1_168 ec12990_3722_1_163 Bool.true Bool.true (ec12990_3722_1_192 e ec12990_3722_1_136 ec12990_3722_1_147 Bool.true Bool.true (ec12990_3722_1_191 e (ec12990_3722_1_63 e) ec12990_3722_1_33 ec12990_3722_1_98 ec12990_3722_1_80 (ec12990_3722_1_193 e (ec12990_3722_1_36 e) ec12990_3722_1_79 (nat_lit 16384000) (ec12990_3722_1_182 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_187 e) ec12990_3722_1_22 ec12990_3722_1_60 (nat_lit 262169) (ec12990_3722_1_233 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 66650212) ec12990_3722_1_30 (ec12990_3722_1_169 e) (Nat.add ec12990_3722_1_131 ec12990_3722_1_144) (ec12990_3722_1_63 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384000) ec12990_3722_1_91) (Nat.mul (nat_lit 262169) ec12990_3722_1_87) (ec12990_3722_1_184 e (ec12990_3722_1_36 e) ec12990_3722_1_91 (nat_lit 16384000) (ec12990_3722_1_179 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e))) (ec12990_3722_1_183 e ec12990_3722_1_22 ec12990_3722_1_87 (nat_lit 262169) (ec12990_3722_1_178 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_175 e) ec12990_3722_1_131 ec12990_3722_1_144 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3722_1_175 e) (ec12990_3722_1_142 e) ec12990_3722_1_33 ec12990_3722_1_75 ec12990_3722_1_99 (ec12990_3722_1_183 e (ec12990_3722_1_137 e) ec12990_3722_1_49 (nat_lit 16384) (ec12990_3722_1_178 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66650212)) (ec12990_3722_1_228 e))) (ec12990_3722_1_184 e ec12990_3722_1_22 ec12990_3722_1_82 (nat_lit 262169) (ec12990_3722_1_179 e ec12990_3722_1_6 ec12990_3722_1_22 (ec12990_3722_1_151 e) (ec12990_3722_1_224 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1245284) ec12990_3722_1_59 (ec12990_3722_1_204 e) (Nat.add ec12990_3722_1_117 ec12990_3722_1_201) (ec12990_3722_1_142 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384) ec12990_3722_1_83) (Nat.mul (nat_lit 262169) ec12990_3722_1_100) (ec12990_3722_1_219 e (ec12990_3722_1_137 e) ec12990_3722_1_83 (nat_lit 16384) (ec12990_3722_1_217 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1245284)) (ec12990_3722_1_238 e))) (ec12990_3722_1_221 e ec12990_3722_1_22 ec12990_3722_1_100 (nat_lit 262169) (ec12990_3722_1_213 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e))) (nat_lit 0) ((by decide +kernel)) (ec12990_3722_1_220 e ec12990_3722_1_117 ec12990_3722_1_201 Bool.false Bool.true (ec12990_3722_1_218 e ec12990_3722_1_112 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3722_1_215 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_20 e) (nat_lit 0) ec12990_3722_1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_3722_1_215 e)) (ec12990_3722_1_217 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_35 (ec12990_3722_1_20 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_3722_1_35 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_3722_1_22 (ec12990_3722_1_7 e) (ec12990_3722_1_12 e ec_h0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec12990_3722_1_220 e ec12990_3722_1_154 ec12990_3722_1_165 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3722_1_215 e) (ec12990_3722_1_156 e) ec12990_3722_1_33 ec12990_3722_1_115 ec12990_3722_1_106 (ec12990_3722_1_221 e (ec12990_3722_1_155 e) ec12990_3722_1_114 (nat_lit 16384) (ec12990_3722_1_213 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e))) (ec12990_3722_1_219 e ec12990_3722_1_22 ec12990_3722_1_93 (nat_lit 262169) (ec12990_3722_1_217 e ec12990_3722_1_2 ec12990_3722_1_22 (ec12990_3722_1_149 e) (ec12990_3722_1_236 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4456852) ec12990_3722_1_28 (ec12990_3722_1_202 e) (Nat.add ec12990_3722_1_122 ec12990_3722_1_158) (ec12990_3722_1_156 e) ec12990_3722_1_33 (Nat.mul (nat_lit 16384) ec12990_3722_1_94) (Nat.mul (nat_lit 262169) ec12990_3722_1_54) (ec12990_3722_1_210 e (ec12990_3722_1_155 e) ec12990_3722_1_94 (nat_lit 16384) (ec12990_3722_1_207 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e))) (ec12990_3722_1_211 e ec12990_3722_1_22 ec12990_3722_1_54 (nat_lit 262169) (ec12990_3722_1_208 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852)) (ec12990_3722_1_234 e))) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_205 e) ec12990_3722_1_122 ec12990_3722_1_158 Bool.true Bool.true (ec12990_3722_1_212 e (ec12990_3722_1_153 e) ec12990_3722_1_39 ec12990_3722_1_67 ec12990_3722_1_81 (ec12990_3722_1_208 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)) (ec12990_3722_1_222 e (nat_lit 100) (ec12990_3722_1_237 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW (ec12990_3722_1_153 e) ec12990_3722_1_116 ec12990_3722_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe ec12990_3722_1_116 (ec12990_3722_1_153 e) h) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec12990_3722_1_116 ec12990_3722_1_39 ec12990_3722_1_152))) (ec12990_3722_1_212 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3722_1_155 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_153 e) ec12990_3722_1_46) ec12990_3722_1_109 ec12990_3722_1_125 (ec12990_3722_1_211 e (ec12990_3722_1_155 e) ec12990_3722_1_96 (nat_lit 65536) (ec12990_3722_1_208 e ec12990_3722_1_15 (ec12990_3722_1_155 e) (ec12990_3722_1_166 e) (ec12990_3722_1_209 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_3722_1_205 e) (ec12990_3722_1_153 e) ec12990_3722_1_46 ec12990_3722_1_66 ec12990_3722_1_86 (ec12990_3722_1_207 e ec12990_3722_1_0 (ec12990_3722_1_153 e) ec12990_3722_1_74 (ec12990_3722_1_230 e)) (ec12990_3722_1_222 e (nat_lit 1048576) (ec12990_3722_1_237 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_3722_1_153 e)).2.1 ((ec12990_3722_1_150 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_3722_1_23 e) ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_7 e) (ec12990_3722_1_239 e ec_h0)))))))) (ec12990_3722_1_218 e ec12990_3722_1_164 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_3722_1_215 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_137 e) (ec12990_3722_1_20 e)) (ec12990_3722_1_155 e) ec12990_3722_1_141 ec12990_3722_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_3722_1_215 e) (ec12990_3722_1_137 e) (ec12990_3722_1_20 e) ec12990_3722_1_70 ec12990_3722_1_107 (ec12990_3722_1_213 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1245284)) (ec12990_3722_1_238 e)) (ec12990_3722_1_213 e ec12990_3722_1_17 (ec12990_3722_1_20 e) (ec12990_3722_1_159 e) (ec12990_3722_1_231 e))) (ec12990_3722_1_217 e ec12990_3722_1_29 (ec12990_3722_1_155 e) (ec12990_3722_1_167 e) (ec12990_3722_1_216 e)) ((ec12990_3722_1_150 e).2.2.2.2.2.2.1 ((ec12990_3722_1_145 e).1 ((ec12990_3722_1_111 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3722_1_127 e) (ec12990_3722_1_23 e) (ec12990_3722_1_129 e) (ec12990_3722_1_240 e ec_h0))) (ec12990_3722_1_239 e ec_h0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3722_1_175 e) ec12990_3722_1_138 Bool.false (nat_lit 16383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_3722_1_175 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3722_1_36 e)) (ec12990_3722_1_137 e) ec12990_3722_1_104 ec12990_3722_1_56 (ec12990_3722_1_183 e (ec12990_3722_1_36 e) ec12990_3722_1_89 (nat_lit 1000) (ec12990_3722_1_178 e ec12990_3722_1_21 (ec12990_3722_1_36 e) (ec12990_3722_1_160 e) (ec12990_3722_1_172 e))) (ec12990_3722_1_179 e (nat_lit 1) (ec12990_3722_1_137 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 66650212)) (ec12990_3722_1_228 e)) (ec12990_3722_1_111 e).2.1))))) (ec12990_3722_1_190 e ec12990_3722_1_132 Bool.true (nat_lit 16383999) (ec12990_3722_1_191 e ec12990_3722_1_40 (ec12990_3722_1_139 e) ec12990_3722_1_73 ec12990_3722_1_101 (ec12990_3722_1_193 e ec12990_3722_1_22 ec12990_3722_1_55 (nat_lit 6552551424) (ec12990_3722_1_182 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 429428010254336000)) (ec12990_3722_1_227 e))) (ec12990_3722_1_189 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec12990_3722_1_40 (ec12990_3722_1_123 e) (ec12990_3722_1_139 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 26214662148) ec12990_3722_1_25 (ec12990_3722_1_194 e) (Nat.add ec12990_3722_1_140 ec12990_3722_1_157) ec12990_3722_1_40 (ec12990_3722_1_123 e) (Nat.mul (nat_lit 6552551424) ec12990_3722_1_58) (ec12990_3722_1_43 ec12990_3722_1_18) (ec12990_3722_1_203 e (nat_lit 6552551424) (ec12990_3722_1_235 e)) (ec12990_3722_1_199 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_196 e) ec12990_3722_1_140 ec12990_3722_1_157 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3722_1_196 e) ec12990_3722_1_124 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3722_1_196 e) ec12990_3722_1_47 (ec12990_3722_1_135 e) ec12990_3722_1_64 ec12990_3722_1_78 (ec12990_3722_1_200 e ec12990_3722_1_22 ec12990_3722_1_53 (nat_lit 100000) (ec12990_3722_1_199 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 26214662148)) (ec12990_3722_1_232 e))) (ec12990_3722_1_197 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 404004) ec12990_3722_1_27 (ec12990_3722_1_170 e) (Nat.add ec12990_3722_1_146 ec12990_3722_1_143) ec12990_3722_1_47 (ec12990_3722_1_135 e) (Nat.mul (nat_lit 100000) ec12990_3722_1_57) (ec12990_3722_1_48 ec12990_3722_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3722_1_174 e) ec12990_3722_1_22 ec12990_3722_1_57 (nat_lit 100000) (ec12990_3722_1_173 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_3722_1_229 e))) (ec12990_3722_1_181 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3722_1_174 e) ec12990_3722_1_146 ec12990_3722_1_143 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3722_1_174 e) ec12990_3722_1_130 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3722_1_174 e) ec12990_3722_1_39 (ec12990_3722_1_38 e) ec12990_3722_1_76 ec12990_3722_1_92 (ec12990_3722_1_185 e ec12990_3722_1_22 ec12990_3722_1_50 (nat_lit 100) (ec12990_3722_1_181 e (nat_lit 1) ec12990_3722_1_22 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404004)) (ec12990_3722_1_229 e))) (ec12990_3722_1_173 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e)) (ec12990_3722_1_51 ec12990_3722_1_120 (ec12990_3722_1_38 e) (ec12990_3722_1_51 ec12990_3722_1_116 ec12990_3722_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_3722_1_116 ec12990_3722_1_39 ec12990_3722_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec12990_3722_1_120 ec12990_3722_1_116 ec12990_3722_1_119.2)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_3722_1_118 (ec12990_3722_1_24 e) (ec12990_3722_1_1 e ec_h0).1 ec12990_3722_1_119.1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_3722_1_174 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3722_1_38 e)) (ec12990_3722_1_135 e) ec12990_3722_1_108 ec12990_3722_1_69 (ec12990_3722_1_185 e (ec12990_3722_1_38 e) ec12990_3722_1_95 (nat_lit 1000) (ec12990_3722_1_181 e ec12990_3722_1_14 (ec12990_3722_1_38 e) (ec12990_3722_1_161 e) (ec12990_3722_1_176 e))) (ec12990_3722_1_173 e ec12990_3722_1_3 (ec12990_3722_1_135 e) ec12990_3722_1_68 (ec12990_3722_1_223 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_3722_1_24 e) ec12990_3722_1_16 ((by decide +kernel))).2.2.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3722_1_196 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3722_1_135 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3722_1_123 e) ec12990_3722_1_46) ec12990_3722_1_97 ec12990_3722_1_133 (ec12990_3722_1_200 e (ec12990_3722_1_135 e) ec12990_3722_1_85 (nat_lit 65536) (ec12990_3722_1_199 e ec12990_3722_1_10 (ec12990_3722_1_135 e) ec12990_3722_1_71 (ec12990_3722_1_226 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_3722_1_196 e) (ec12990_3722_1_123 e) ec12990_3722_1_46 ec12990_3722_1_90 ec12990_3722_1_72 (ec12990_3722_1_197 e ec12990_3722_1_18 (ec12990_3722_1_123 e) (ec12990_3722_1_162 e) (ec12990_3722_1_195 e)) (ec12990_3722_1_203 e (nat_lit 1048576) (ec12990_3722_1_235 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_3722_1_123 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_3722_1_24 e) ec12990_3722_1_16 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec12990_3722_1_139 e) (ec12990_3722_1_123 e) (ec12990_3722_1_126 e).2))))) (ec12990_3722_1_192 e ec12990_3722_1_103 ec12990_3722_1_148 Bool.true Bool.false (ec12990_3722_1_190 e ec12990_3722_1_65 Bool.true (nat_lit 107357002530553830) (ec12990_3722_1_191 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3722_1_22 (nat_lit 0) ec12990_3722_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_3722_1_187 e)) (ec12990_3722_1_233 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec12990_3722_1_190 e ec12990_3722_1_134 Bool.false (nat_lit 16383999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3722_1_187 e) (ec12990_3722_1_139 e) (ec12990_3722_1_36 e) ec12990_3722_1_102 ec12990_3722_1_77 (ec12990_3722_1_182 e ec12990_3722_1_19 (ec12990_3722_1_139 e) (ec12990_3722_1_128 e) (ec12990_3722_1_186 e)) (ec12990_3722_1_189 e ec12990_3722_1_9 (ec12990_3722_1_36 e) ec12990_3722_1_84 (ec12990_3722_1_225 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_3722_1_127 e) (ec12990_3722_1_23 e) (ec12990_3722_1_240 e ec_h0) (ec12990_3722_1_129 e)))))) ((by decide +kernel))

private theorem ec12990_3847_1_0 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.ellScale e ec_h0

private theorem ec12990_3847_1_8 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Mobile.Config.ℓ (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_0 e ec_h0).2

private theorem ec12990_3847_1_9 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.k (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_8 e ec_h0).1

private theorem ec12990_3847_1_29 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_19 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_19 e) → @LE.le Real Real.instLE (ec12990_3847_1_19 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_19 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_3847_1_19 e)

private theorem ec12990_3847_1_32 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec12990_3847_1_21 e)

private theorem ec12990_3847_1_43 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_6 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 (ec12990_3847_1_6 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec12990_3847_1_8 e ec_h0).2

private theorem ec12990_3847_1_44 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_32 e ec12990_3847_1_18 ((by decide +kernel))).2

private theorem ec12990_3847_1_45 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec12990_3847_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_21 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_21 e) → @LE.le Real Real.instLE (ec12990_3847_1_21 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec12990_3847_1_21 e) ec12990_3847_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_32 e ec12990_3847_1_15 ((by decide +kernel))).2

private theorem ec12990_3847_1_54 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec12990_3847_1_49)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec12990_3847_1_49)) ec12990_3847_1_49) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec12990_3847_1_49

private theorem ec12990_3847_1_65 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3847_1_64 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec12990_3847_1_64 e))) (ec12990_3847_1_64 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec12990_3847_1_64 e)

private theorem ec12990_3847_1_67 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec12990_3847_1_64 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_65 e).1

private theorem ec12990_3847_1_75 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_63 e) → @LE.le Real Real.instLE (ec12990_3847_1_63 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_63 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_63 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_3847_1_63 e) (ec12990_3847_1_6 e)

private theorem ec12990_3847_1_76 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)

private theorem ec12990_3847_1_78 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_61 e) → @LE.le Real Real.instLE (ec12990_3847_1_61 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec12990_3847_1_6 e) → @LE.le Real Real.instLE (ec12990_3847_1_6 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_61 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec12990_3847_1_6 e)))))))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec12990_3847_1_76 e).2.2.2.2

private theorem ec12990_3847_1_119 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_21 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_66 e) (ec12990_3847_1_21 e) (ec12990_3847_1_67 e) (ec12990_3847_1_9 e ec_h0)

private theorem ec12990_3847_1_154 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_83 e) ec12990_3847_1_59) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 4) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec12990_3847_1_83 e) ec12990_3847_1_59 Bool.false (nat_lit 1) (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv ec12990_3847_1_50 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 4)))

private theorem ec12990_3847_1_169 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_17 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_170 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_17 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_171 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_17 (ec12990_3847_1_163 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)

private theorem ec12990_3847_1_173 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_172 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_3847_1_172 e)

private theorem ec12990_3847_1_174 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec12990_3847_1_172 e)

private theorem ec12990_3847_1_178 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec12990_3847_1_61 e) (ec12990_3847_1_6 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec12990_3847_1_76 e).1 ((ec12990_3847_1_44 e).1 (ec12990_3847_1_119 e ec_h0)) (ec12990_3847_1_43 e ec_h0)

private theorem ec12990_3847_1_188 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) ec12990_3847_1_38 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) ec12990_3847_1_52 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) (Nat.add ec12990_3847_1_38 ec12990_3847_1_52) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3847_1_172 e) ec12990_3847_1_38 ec12990_3847_1_52

private theorem ec12990_3847_1_217 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (ec12990_3847_1_83 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_17 ec12990_3847_1_7) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_170 e ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)

private theorem ec12990_3847_1_218 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_7 (ec12990_3847_1_132 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)

private theorem ec12990_3847_1_227 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_123 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_17 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_169 e (nat_lit 1) (ec12990_3847_1_123 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_3847_1_218 e)

private theorem ec12990_3847_1_240 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_90 (ec12990_3847_1_238 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_241 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_242 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_243 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1336554160686000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1336554160686000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1336554160686000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)

private theorem ec12990_3847_1_244 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_245 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_246 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_247 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_248 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_249 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_250 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_251 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_252 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_253 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3847_1_239 e)

private theorem ec12990_3847_1_254 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_22 ec12990_3847_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec12990_3847_1_22) (Nat.mul n ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e ec12990_3847_1_22 ec12990_3847_1_96

private theorem ec12990_3847_1_257 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_172 e) (Nat.add ec12990_3847_1_33 ec12990_3847_1_34) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec12990_3847_1_172 e) (ec12990_3847_1_83 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec12990_3847_1_123 e)) ec12990_3847_1_33 ec12990_3847_1_34 (ec12990_3847_1_169 e ec12990_3847_1_7 (ec12990_3847_1_83 e) (ec12990_3847_1_132 e) (ec12990_3847_1_171 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec12990_3847_1_172 e) (ec12990_3847_1_123 e) ec12990_3847_1_25 (nat_lit 4) (ec12990_3847_1_170 e (nat_lit 1) (ec12990_3847_1_123 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec12990_3847_1_218 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec12990_3847_1_123 e) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 3) (ec12990_3847_1_154 e))

private theorem ec12990_3847_1_259 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_89 (ec12990_3847_1_237 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e)

private theorem ec12990_3847_1_260 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_88 (ec12990_3847_1_236 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e)

private theorem ec12990_3847_1_261 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_30 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_88) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e)

private theorem ec12990_3847_1_262 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_86 (ec12990_3847_1_234 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)

private theorem ec12990_3847_1_263 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_84 (ec12990_3847_1_233 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e)

private theorem ec12990_3847_1_264 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_80 (ec12990_3847_1_231 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e)

private theorem ec12990_3847_1_265 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_14 e)) ec12990_3847_1_143 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e))) (Nat.add ec12990_3847_1_141 ec12990_3847_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_248 e (ec12990_3847_1_71 e) (ec12990_3847_1_14 e) ec12990_3847_1_141 ec12990_3847_1_143 (ec12990_3847_1_243 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e))

private theorem ec12990_3847_1_266 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_77 (ec12990_3847_1_228 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_267 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_268 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_85 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_77) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_77 (ec12990_3847_1_85 e) (ec12990_3847_1_228 e) (ec12990_3847_1_264 e)

private theorem ec12990_3847_1_269 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_12) ec12990_3847_1_93 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12)) (Nat.add ec12990_3847_1_139 ec12990_3847_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_248 e (ec12990_3847_1_85 e) ec12990_3847_1_12 ec12990_3847_1_139 ec12990_3847_1_93 (ec12990_3847_1_268 e)

private theorem ec12990_3847_1_270 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_28 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_271 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_28 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_74) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_272 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_74 (ec12990_3847_1_226 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_74 (ec12990_3847_1_28 e) (ec12990_3847_1_226 e) (ec12990_3847_1_266 e)

private theorem ec12990_3847_1_273 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_3847_1_30 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_146 ec12990_3847_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_68 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec12990_3847_1_30 e)) ec12990_3847_1_146 ec12990_3847_1_152 (ec12990_3847_1_243 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)) (ec12990_3847_1_251 e (ec12990_3847_1_30 e) ec12990_3847_1_148 (nat_lit 10) (ec12990_3847_1_261 e))

private theorem ec12990_3847_1_274 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_146 ec12990_3847_1_152) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_273 e (ec12990_3847_1_45 e).2.1

private theorem ec12990_3847_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e))) (Nat.mul (nat_lit 1000) ec12990_3847_1_135) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e (ec12990_3847_1_28 e) ec12990_3847_1_135 (nat_lit 1000) (ec12990_3847_1_271 e)

private theorem ec12990_3847_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) (Nat.mul (nat_lit 2) ec12990_3847_1_134) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e (ec12990_3847_1_28 e) ec12990_3847_1_134 (nat_lit 2) (ec12990_3847_1_270 e)

private theorem ec12990_3847_1_277 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_278 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_70) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_279 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_70 (ec12990_3847_1_224 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_70 (ec12990_3847_1_72 e) (ec12990_3847_1_224 e) (ec12990_3847_1_272 e)

private theorem ec12990_3847_1_280 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_196) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_196 Bool.false (nat_lit 49) (ec12990_3847_1_274 e)

private theorem ec12990_3847_1_281 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_72 e) ec12990_3847_1_131 → @Eq Real (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) (ec12990_3847_1_72 e) ec12990_3847_1_140 ec12990_3847_1_131 (ec12990_3847_1_275 e)

private theorem ec12990_3847_1_282 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e))) (Nat.mul (nat_lit 65536) ec12990_3847_1_133) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e (ec12990_3847_1_72 e) ec12990_3847_1_133 (nat_lit 65536) (ec12990_3847_1_278 e)

private theorem ec12990_3847_1_283 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) (Nat.add ec12990_3847_1_147 ec12990_3847_1_144) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_68 e) (ec12990_3847_1_14 e) ec12990_3847_1_147 ec12990_3847_1_144 (ec12990_3847_1_242 e ec12990_3847_1_86 (ec12990_3847_1_68 e) (ec12990_3847_1_234 e) (ec12990_3847_1_260 e)) (ec12990_3847_1_242 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e))

private theorem ec12990_3847_1_284 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_60 (ec12990_3847_1_220 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_285 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_286 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_87 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_60) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_60 (ec12990_3847_1_87 e) (ec12990_3847_1_220 e) (ec12990_3847_1_279 e)

private theorem ec12990_3847_1_287 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) ec12990_3847_1_165 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) ec12990_3847_1_136 ec12990_3847_1_165 (ec12990_3847_1_282 e)

private theorem ec12990_3847_1_288 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_71 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_30 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_153 ec12990_3847_1_142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_30 e)) (ec12990_3847_1_71 e) ec12990_3847_1_153 ec12990_3847_1_142 (ec12990_3847_1_244 e (ec12990_3847_1_30 e) ec12990_3847_1_149 (nat_lit 1000) (ec12990_3847_1_243 e ec12990_3847_1_88 (ec12990_3847_1_30 e) (ec12990_3847_1_236 e) (ec12990_3847_1_259 e))) (ec12990_3847_1_242 e ec12990_3847_1_80 (ec12990_3847_1_71 e) (ec12990_3847_1_231 e) (ec12990_3847_1_263 e))

private theorem ec12990_3847_1_289 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_153 ec12990_3847_1_142) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_288 e (ec12990_3847_1_44 e).2.1

private theorem ec12990_3847_1_290 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) ec12990_3847_1_193 → @Eq Real (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) ec12990_3847_1_128 ec12990_3847_1_193 (ec12990_3847_1_286 e)

private theorem ec12990_3847_1_291 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_56 (ec12990_3847_1_215 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_292 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_293 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_69 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_56) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_56 (ec12990_3847_1_69 e) (ec12990_3847_1_215 e) (ec12990_3847_1_284 e)

private theorem ec12990_3847_1_294 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_194) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_194 Bool.false (nat_lit 49) (ec12990_3847_1_289 e)

private theorem ec12990_3847_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) ec12990_3847_1_137 → @Eq Real (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) ec12990_3847_1_125 ec12990_3847_1_137 (ec12990_3847_1_293 e)

private theorem ec12990_3847_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_87 e) ec12990_3847_1_129 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) (Nat.add ec12990_3847_1_126 ec12990_3847_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_69 e) (ec12990_3847_1_87 e) ec12990_3847_1_126 ec12990_3847_1_129 (ec12990_3847_1_292 e)

private theorem ec12990_3847_1_297 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_130 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_298 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_51) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_299 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_51 (ec12990_3847_1_211 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_51 (ec12990_3847_1_130 e) (ec12990_3847_1_211 e) (ec12990_3847_1_291 e)

private theorem ec12990_3847_1_300 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e))) (Nat.add ec12990_3847_1_141 ec12990_3847_1_143) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_265 e (ec12990_3847_1_243 e ec12990_3847_1_84 (ec12990_3847_1_14 e) (ec12990_3847_1_233 e) (ec12990_3847_1_262 e))

private theorem ec12990_3847_1_301 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_195 ec12990_3847_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_195 ec12990_3847_1_197 Bool.false Bool.false (ec12990_3847_1_294 e)

private theorem ec12990_3847_1_302 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_64 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_303 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_46 (ec12990_3847_1_200 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_304 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_64 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_46) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_46 (ec12990_3847_1_64 e) (ec12990_3847_1_200 e) (ec12990_3847_1_299 e)

private theorem ec12990_3847_1_305 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) ec12990_3847_1_181 → @Eq Real (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_121 ec12990_3847_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) ec12990_3847_1_121 ec12990_3847_1_181 (ec12990_3847_1_297 e)

private theorem ec12990_3847_1_306 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_85 e) ec12990_3847_1_138 → @Eq Real (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) (ec12990_3847_1_85 e) ec12990_3847_1_192 ec12990_3847_1_138 (ec12990_3847_1_300 e)

private theorem ec12990_3847_1_307 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_31 ec12990_3847_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) (Nat.add ec12990_3847_1_118 ec12990_3847_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_246 e (ec12990_3847_1_64 e) ec12990_3847_1_31 ec12990_3847_1_118 ec12990_3847_1_102 (ec12990_3847_1_302 e)

private theorem ec12990_3847_1_308 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_73 e) ec12990_3847_1_115 → @Eq Real (ec12990_3847_1_73 e) (ec12990_3847_1_64 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (ec12990_3847_1_64 e) (ec12990_3847_1_73 e) ec12990_3847_1_117 ec12990_3847_1_115 (ec12990_3847_1_304 e)

private theorem ec12990_3847_1_309 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec12990_3847_1_73 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_310 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_42 ec12990_3847_1_190 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_311 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (ec12990_3847_1_73 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_42) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_42 (ec12990_3847_1_73 e) ec12990_3847_1_190 (ec12990_3847_1_303 e)

private theorem ec12990_3847_1_312 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_49) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_313 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_41 ec12990_3847_1_167 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_314 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_41) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_41 ec12990_3847_1_49 ec12990_3847_1_167 (ec12990_3847_1_310 e)

private theorem ec12990_3847_1_315 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_30 e) ec12990_3847_1_148 → @LE.le Real Real.instLE (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_247 e (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) ec12990_3847_1_116 ec12990_3847_1_148 (ec12990_3847_1_309 e)

private theorem ec12990_3847_1_316 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (ec12990_3847_1_127 e) (ec12990_3847_1_130 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_150 ec12990_3847_1_120) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (ec12990_3847_1_127 e) (ec12990_3847_1_130 e) ec12990_3847_1_150 ec12990_3847_1_120 (ec12990_3847_1_243 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e)) (ec12990_3847_1_298 e)

private theorem ec12990_3847_1_317 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_39 ec12990_3847_1_145 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_318 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_319 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_39) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_39 ec12990_3847_1_58 ec12990_3847_1_145 (ec12990_3847_1_313 e)

private theorem ec12990_3847_1_320 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_58 ec12990_3847_1_111 → @Eq Real ec12990_3847_1_58 ec12990_3847_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e ec12990_3847_1_49 ec12990_3847_1_58 ec12990_3847_1_114 ec12990_3847_1_111 (ec12990_3847_1_312 e)

private theorem ec12990_3847_1_321 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_36 ec12990_3847_1_95 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_322 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_323 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_36) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_36 ec12990_3847_1_57 ec12990_3847_1_95 (ec12990_3847_1_317 e)

private theorem ec12990_3847_1_324 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_28 e) ec12990_3847_1_134 → @LE.le Real Real.instLE ec12990_3847_1_58 (ec12990_3847_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_247 e ec12990_3847_1_58 (ec12990_3847_1_28 e) ec12990_3847_1_112 ec12990_3847_1_134 (ec12990_3847_1_319 e)

private theorem ec12990_3847_1_325 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_326 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_27) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_327 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_27 ec12990_3847_1_81 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_27 ec12990_3847_1_11 ec12990_3847_1_81 (ec12990_3847_1_321 e)

private theorem ec12990_3847_1_328 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57)) (Nat.mul (nat_lit 100) ec12990_3847_1_108) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e ec12990_3847_1_57 ec12990_3847_1_108 (nat_lit 100) (ec12990_3847_1_322 e)

private theorem ec12990_3847_1_329 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_330 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_16) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_331 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_16 ec12990_3847_1_53 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_16 ec12990_3847_1_10 ec12990_3847_1_53 (ec12990_3847_1_327 e)

private theorem ec12990_3847_1_332 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) (Nat.mul (nat_lit 2) ec12990_3847_1_105) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_251 e ec12990_3847_1_11 ec12990_3847_1_105 (nat_lit 2) (ec12990_3847_1_325 e)

private theorem ec12990_3847_1_333 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_57 ec12990_3847_1_107 → @Eq Real ec12990_3847_1_11 ec12990_3847_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e ec12990_3847_1_11 ec12990_3847_1_57 ec12990_3847_1_104 ec12990_3847_1_107 (ec12990_3847_1_326 e)

private theorem ec12990_3847_1_334 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) ec12990_3847_1_99 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) ec12990_3847_1_110 ec12990_3847_1_99 (ec12990_3847_1_328 e)

private theorem ec12990_3847_1_335 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec12990_3847_1_73 e) (ec12990_3847_1_30 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_315 e (ec12990_3847_1_261 e)

private theorem ec12990_3847_1_336 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_116 ec12990_3847_1_148) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_335 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec12990_3847_1_66 e) (ec12990_3847_1_21 e) (ec12990_3847_1_9 e ec_h0) (ec12990_3847_1_67 e))

private theorem ec12990_3847_1_337 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 ec12990_3847_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_338 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 ec12990_3847_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_339 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) ec12990_3847_1_1 ec12990_3847_1_35 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_241 e ec12990_3847_1_1 ec12990_3847_1_22 ec12990_3847_1_35 (ec12990_3847_1_331 e)

private theorem ec12990_3847_1_340 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10)) ec12990_3847_1_101 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec12990_3847_1_239 e) ec12990_3847_1_10 ec12990_3847_1_101 (ec12990_3847_1_330 e)

private theorem ec12990_3847_1_341 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) ec12990_3847_1_109 → @Eq Real ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_252 e ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) ec12990_3847_1_103 ec12990_3847_1_109 (ec12990_3847_1_329 e)

private theorem ec12990_3847_1_342 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_183) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_183 Bool.false (nat_lit 49499) (ec12990_3847_1_336 e ec_h0)

private theorem ec12990_3847_1_343 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec12990_3847_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_242 e (nat_lit 1) ec12990_3847_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1336554160686000)) (ec12990_3847_1_339 e)

private theorem ec12990_3847_1_344 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec12990_3847_1_90 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_243 e (nat_lit 1) ec12990_3847_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1336554160686000)) (ec12990_3847_1_339 e)

private theorem ec12990_3847_1_345 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22)) (Nat.mul (nat_lit 100) ec12990_3847_1_97) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_244 e ec12990_3847_1_22 ec12990_3847_1_97 (nat_lit 100) (ec12990_3847_1_338 e)

private theorem ec12990_3847_1_346 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec12990_3847_1_22) (Nat.mul (nat_lit 1048576) ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_254 e (nat_lit 1048576) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_347 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) (Nat.mul (nat_lit 70) ec12990_3847_1_96) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_254 e (nat_lit 70) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_348 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_12 ec12990_3847_1_94 → @Eq Real ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) ec12990_3847_1_12 ec12990_3847_1_101 ec12990_3847_1_94 (ec12990_3847_1_340 e)

private theorem ec12990_3847_1_349 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add (nat_lit 0) ec12990_3847_1_96) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_253 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec12990_3847_1_22 (nat_lit 0) ec12990_3847_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec12990_3847_1_239 e)) (ec12990_3847_1_337 e)

private theorem ec12990_3847_1_350 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add (nat_lit 0) ec12990_3847_1_96) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_349 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

private theorem ec12990_3847_1_351 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) ec12990_3847_1_49 ec12990_3847_1_113 → @Eq Real ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) ec12990_3847_1_49 ec12990_3847_1_100 ec12990_3847_1_113 (ec12990_3847_1_345 e)

private theorem ec12990_3847_1_352 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_72 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_281 e (ec12990_3847_1_277 e)

private theorem ec12990_3847_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_140 ec12990_3847_1_131) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_352 e (ec12990_3847_1_29 e ec12990_3847_1_18 ((by decide +kernel))).2.2.1

private theorem ec12990_3847_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 324351295477929)) ec12990_3847_1_98) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_98 Bool.true (nat_lit 324351295477929) (ec12990_3847_1_350 e)

private theorem ec12990_3847_1_355 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999)) ec12990_3847_1_185) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_185 Bool.false (nat_lit 3244031999) (ec12990_3847_1_353 e)

private theorem ec12990_3847_1_356 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_85 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_71 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_306 e (ec12990_3847_1_267 e)

private theorem ec12990_3847_1_357 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_192 ec12990_3847_1_138) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_356 e ((ec12990_3847_1_78 e).2.2.2.2.2.2.1 (ec12990_3847_1_178 e ec_h0))

private theorem ec12990_3847_1_358 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_69 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec12990_3847_1_28 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_295 e (ec12990_3847_1_276 e)

private theorem ec12990_3847_1_359 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_125 ec12990_3847_1_137) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_358 e (ec12990_3847_1_29 e ec12990_3847_1_13 ((by decide +kernel))).2.2.1

private theorem ec12990_3847_1_360 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_87 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_68 e) (ec12990_3847_1_14 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_290 e (ec12990_3847_1_283 e)

private theorem ec12990_3847_1_361 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_128 ec12990_3847_1_193) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_360 e ((ec12990_3847_1_75 e).2.2.2.2.2.2.2.2.2.2.1 ((ec12990_3847_1_75 e).1 ((ec12990_3847_1_45 e).1 (ec12990_3847_1_119 e ec_h0)) (ec12990_3847_1_43 e ec_h0)))

private theorem ec12990_3847_1_362 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_208) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_208 Bool.false (nat_lit 49) (ec12990_3847_1_357 e ec_h0)

private theorem ec12990_3847_1_363 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_182) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_182 Bool.false (nat_lit 49) (ec12990_3847_1_359 e)

private theorem ec12990_3847_1_364 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_195 ec12990_3847_1_197) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_301 e (ec12990_3847_1_280 e)

private theorem ec12990_3847_1_365 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) (Nat.add ec12990_3847_1_126 ec12990_3847_1_129) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_296 e (ec12990_3847_1_285 e)

private theorem ec12990_3847_1_366 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_207) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_207 Bool.false (nat_lit 49) (ec12990_3847_1_361 e ec_h0)

private theorem ec12990_3847_1_367 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_184 ec12990_3847_1_216) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_184 ec12990_3847_1_216 Bool.false Bool.false (ec12990_3847_1_363 e)

private theorem ec12990_3847_1_368 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_222 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_209 ec12990_3847_1_222) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_209 ec12990_3847_1_222 Bool.false Bool.false (ec12990_3847_1_366 e ec_h0)

private theorem ec12990_3847_1_369 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE ec12990_3847_1_58 (ec12990_3847_1_28 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_324 e (ec12990_3847_1_270 e)

private theorem ec12990_3847_1_370 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_112 ec12990_3847_1_134) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_369 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec12990_3847_1_55 (ec12990_3847_1_19 e) (ec12990_3847_1_0 e ec_h0).1 ec12990_3847_1_54.1)

private theorem ec12990_3847_1_371 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_179) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_179 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_370 e ec_h0)

private theorem ec12990_3847_1_372 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_180 ec12990_3847_1_186) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_180 ec12990_3847_1_186 Bool.false Bool.false (ec12990_3847_1_371 e ec_h0)

private theorem ec12990_3847_1_373 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12)) (Nat.add ec12990_3847_1_139 ec12990_3847_1_93) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_269 e (ec12990_3847_1_344 e)

private theorem ec12990_3847_1_374 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_73 e) (ec12990_3847_1_64 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_308 e (ec12990_3847_1_311 e)

private theorem ec12990_3847_1_375 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_117 ec12990_3847_1_115) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_374 e (ec12990_3847_1_65 e).2

private theorem ec12990_3847_1_376 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (ec12990_3847_1_127 e) ec12990_3847_1_151 → @Eq Real (ec12990_3847_1_127 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_249 e (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) (ec12990_3847_1_127 e) ec12990_3847_1_175 ec12990_3847_1_151 (ec12990_3847_1_373 e)

private theorem ec12990_3847_1_377 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_176) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_176 Bool.false (nat_lit 49499) (ec12990_3847_1_375 e)

private theorem ec12990_3847_1_378 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_127 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_85 e) ec12990_3847_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_376 e (ec12990_3847_1_242 e ec12990_3847_1_89 (ec12990_3847_1_127 e) (ec12990_3847_1_237 e) (ec12990_3847_1_240 e))

private theorem ec12990_3847_1_379 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_175 ec12990_3847_1_151) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_378 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec12990_3847_1_123 e) (ec12990_3847_1_83 e) Bool.false (nat_lit 1) (nat_lit 4) (ec12990_3847_1_154 e) ((by decide +kernel))).1 (ec12990_3847_1_178 e ec_h0))

private theorem ec12990_3847_1_380 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_58 ec12990_3847_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_320 e (ec12990_3847_1_318 e)

private theorem ec12990_3847_1_381 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_114 ec12990_3847_1_111) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_380 e ec12990_3847_1_54.2

private theorem ec12990_3847_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_204) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_250 e ec12990_3847_1_204 Bool.false (nat_lit 49) (ec12990_3847_1_379 e ec_h0)

private theorem ec12990_3847_1_383 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_166) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_166 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_381 e)

private theorem ec12990_3847_1_384 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_202 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_206 ec12990_3847_1_202) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_206 ec12990_3847_1_202 Bool.false Bool.false (ec12990_3847_1_382 e ec_h0)

private theorem ec12990_3847_1_385 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_168 ec12990_3847_1_177) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_168 ec12990_3847_1_177 Bool.false Bool.false (ec12990_3847_1_383 e)

private theorem ec12990_3847_1_386 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec12990_3847_1_239 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) (Nat.add ec12990_3847_1_118 ec12990_3847_1_102) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_307 e (ec12990_3847_1_346 e)

private theorem ec12990_3847_1_387 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_11 ec12990_3847_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_333 e (ec12990_3847_1_323 e)

private theorem ec12990_3847_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_104 ec12990_3847_1_107) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_387 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false)

private theorem ec12990_3847_1_389 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_49 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_351 e (ec12990_3847_1_314 e)

private theorem ec12990_3847_1_390 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_100 ec12990_3847_1_113) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_389 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec12990_3847_1_49 ec12990_3847_1_22 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100)))

private theorem ec12990_3847_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 99)) ec12990_3847_1_158) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_158 Bool.false (nat_lit 99) (ec12990_3847_1_388 e)

private theorem ec12990_3847_1_392 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 3244031999899)) ec12990_3847_1_161) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_161 Bool.false (nat_lit 3244031999899) (ec12990_3847_1_390 e)

private theorem ec12990_3847_1_393 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_162 ec12990_3847_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_162 ec12990_3847_1_214 Bool.false Bool.false (ec12990_3847_1_391 e)

private theorem ec12990_3847_1_394 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec12990_3847_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_341 e (ec12990_3847_1_332 e)

private theorem ec12990_3847_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_103 ec12990_3847_1_109) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_394 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))

private theorem ec12990_3847_1_396 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_164 ec12990_3847_1_187) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_164 ec12990_3847_1_187 Bool.false Bool.false (ec12990_3847_1_392 e)

private theorem ec12990_3847_1_397 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec12990_3847_1_130 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_69 e) (ec12990_3847_1_87 e)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_121 ec12990_3847_1_181) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_305 e (ec12990_3847_1_365 e)

private theorem ec12990_3847_1_398 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec12990_3847_1_57) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec12990_3847_1_22) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_334 e (ec12990_3847_1_347 e)

private theorem ec12990_3847_1_399 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_110 ec12990_3847_1_99) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_398 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec12990_3847_1_400 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_157) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_157 Bool.false (nat_lit 49) (ec12990_3847_1_395 e)

private theorem ec12990_3847_1_401 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_159 ec12990_3847_1_212) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_159 ec12990_3847_1_212 Bool.true Bool.false (ec12990_3847_1_399 e)

private theorem ec12990_3847_1_402 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real ec12990_3847_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec12990_3847_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_348 e (ec12990_3847_1_343 e)

private theorem ec12990_3847_1_403 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_101 ec12990_3847_1_94) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_402 e (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv Bool.false (nat_lit 4))

private theorem ec12990_3847_1_404 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49)) ec12990_3847_1_155) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_155 Bool.false (nat_lit 49) (ec12990_3847_1_403 e)

private theorem ec12990_3847_1_405 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_160 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_156 ec12990_3847_1_160) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_156 ec12990_3847_1_160 Bool.false Bool.false (ec12990_3847_1_404 e)

private theorem ec12990_3847_1_406 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec12990_3847_1_72 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec12990_3847_1_64 e) ec12990_3847_1_31) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_287 e (ec12990_3847_1_386 e)

private theorem ec12990_3847_1_407 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_136 ec12990_3847_1_165) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_406 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec12990_3847_1_64 e)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_3847_1_19 e) ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1)

private theorem ec12990_3847_1_408 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.mul (Nat.succ (nat_lit 49499)) ec12990_3847_1_198) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_250 e ec12990_3847_1_198 Bool.true (nat_lit 49499) (ec12990_3847_1_407 e)

private theorem ec12990_3847_1_409 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_180 ec12990_3847_1_186) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_372 e ec_h0 (ec12990_3847_1_342 e ec_h0)

private theorem ec12990_3847_1_410 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_210 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_199 ec12990_3847_1_210) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_199 ec12990_3847_1_210 Bool.true Bool.false (ec12990_3847_1_408 e)

private theorem ec12990_3847_1_411 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_184 ec12990_3847_1_216) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_367 e (ec12990_3847_1_364 e)

private theorem ec12990_3847_1_412 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_164 ec12990_3847_1_187) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_396 e (ec12990_3847_1_355 e)

private theorem ec12990_3847_1_413 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_225 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_213 ec12990_3847_1_225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_213 ec12990_3847_1_225 Bool.false Bool.false (ec12990_3847_1_412 e)

private theorem ec12990_3847_1_414 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_168 ec12990_3847_1_177) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_385 e (ec12990_3847_1_377 e)

private theorem ec12990_3847_1_415 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_199 ec12990_3847_1_210) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_410 e (ec12990_3847_1_362 e ec_h0)

private theorem ec12990_3847_1_416 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_223 ec12990_3847_1_232) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_223 ec12990_3847_1_232 Bool.true Bool.false (ec12990_3847_1_415 e ec_h0)

private theorem ec12990_3847_1_417 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_156 ec12990_3847_1_160) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_405 e (ec12990_3847_1_400 e)

private theorem ec12990_3847_1_418 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_203 ec12990_3847_1_221) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_245 e ec12990_3847_1_203 ec12990_3847_1_221 Bool.false Bool.false (ec12990_3847_1_417 e)

private theorem ec12990_3847_1_419 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_162 ec12990_3847_1_214) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_393 e (ec12990_3847_1_409 e ec_h0)

private theorem ec12990_3847_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_159 ec12990_3847_1_212) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_401 e (ec12990_3847_1_414 e)

private theorem ec12990_3847_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_213 ec12990_3847_1_225) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec12990_3847_1_413 e (ec12990_3847_1_411 e)

private theorem ec12990_3847_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_203 ec12990_3847_1_221) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_418 e (ec12990_3847_1_419 e ec_h0)

private theorem ec12990_3847_1_423 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) ec12990_3847_1_255 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec12990_3847_1_239 e) (Nat.add ec12990_3847_1_230 ec12990_3847_1_255) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec12990_3847_1_245 e ec12990_3847_1_230 ec12990_3847_1_255 Bool.false Bool.true (ec12990_3847_1_422 e ec_h0)

private theorem ec12990_3847_1_424 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) → @LT.lt Real Real.instLT (ec12990_3847_1_122 e) (ec12990_3847_1_124 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec12990_3847_1_124 e) (ec12990_3847_1_122 e) h

private theorem ec12990_3847_1_425 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1336554160686000) ec12990_3847_1_90 (ec12990_3847_1_238 e) (Nat.add ec12990_3847_1_256 ec12990_3847_1_258) (ec12990_3847_1_245 e ec12990_3847_1_256 ec12990_3847_1_258 Bool.true Bool.true (ec12990_3847_1_245 e ec12990_3847_1_229 ec12990_3847_1_235 Bool.true Bool.false (ec12990_3847_1_245 e ec12990_3847_1_205 ec12990_3847_1_219 Bool.true Bool.true (ec12990_3847_1_245 e ec12990_3847_1_191 ec12990_3847_1_106 Bool.true Bool.true (ec12990_3847_1_250 e ec12990_3847_1_189 Bool.true (nat_lit 49) (ec12990_3847_1_316 e (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.false (ec12990_3847_1_123 e) (ec12990_3847_1_124 e) (ec12990_3847_1_424 e h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (nat_lit 0) ec12990_3847_1_26 (ec12990_3847_1_174 e) (ec12990_3847_1_227 e) (nat_lit 3) ((by decide +kernel)) (ec12990_3847_1_188 e Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_83 e) (nat_lit 0) ec12990_3847_1_37 (ec12990_3847_1_173 e) (ec12990_3847_1_217 e) (ec12990_3847_1_178 e ec_h0)) (ec12990_3847_1_257 e)))))) (ec12990_3847_1_354 e)) (ec12990_3847_1_420 e)) (ec12990_3847_1_421 e)) (ec12990_3847_1_423 e ec_h0 (ec12990_3847_1_416 e ec_h0 (ec12990_3847_1_368 e ec_h0 (ec12990_3847_1_384 e ec_h0 (ec12990_3847_1_250 e ec12990_3847_1_201 Bool.false (nat_lit 49) (ec12990_3847_1_397 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec12990_3847_1_62 e) (ec12990_3847_1_82 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (ec12990_3847_1_124 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 20) ec12990_3847_1_17 (ec12990_3847_1_163 e) ec12990_3847_1_79 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_123 e) (nat_lit 0) ec12990_3847_1_26 (ec12990_3847_1_174 e) (ec12990_3847_1_227 e) (nat_lit 3) ((by decide +kernel)) Bool.false (ec12990_3847_1_188 e Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec12990_3847_1_172 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_83 e) (nat_lit 0) ec12990_3847_1_37 (ec12990_3847_1_173 e) (ec12990_3847_1_217 e) ((ec12990_3847_1_78 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec12990_3847_1_21 e) ec12990_3847_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 500))).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec12990_3847_1_6 e) (ec12990_3847_1_43 e ec_h0)))) (ec12990_3847_1_257 e))) (ec12990_3847_1_424 e h)))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real Real.instLE ec12990_3722_1_116 (ec12990_3722_1_153 e)) (ec12990_3722_1_241 e ec_h0)))
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le le_rfl).trans (by
    
      exact (by rename_i ec_h0; exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec12990_3847_1_124 e) (ec12990_3847_1_122 e)) (ec12990_3847_1_425 e ec_h0))))
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))

end Demo

variable {z : e.SampleData}

lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _

/-! ## Amplification -/

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end

section
-- module Solutions.OAIQ840LP.Transcendence_Mobile_Transfer
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.isAlgebraic_algebraicClosure_rat _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Height, transfer, and paying for all collapse steps

Charge the unit specializations by a single normalized weight: 1 at
archimedean places, plus the height charges of moves and samples
divided by their respective bounds. Places of very high weight
can be thrown out. This is useful because in estimating a trail's
total precision we charge only for the instruction sizes in the
*first* machine.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith Emb

variable {e : Layout} {w : e.WorldData} {z : e.SampleData} {G : Strategy e.setup}
  {t r : ℝ}

variable [Big e]

private theorem ec23643_5585_1_353 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_5585_1_250 e) ec23643_5585_1_231) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.right (ec23643_5585_1_250 e) ec23643_5585_1_231 Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec23643_5585_1_420 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_421 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_29 (ec23643_5585_1_416 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_422 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_5585_1_29 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e)

private theorem ec23643_5585_1_469 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_363 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)

private theorem ec23643_5585_1_587 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23643_5585_1_358 e) (ec23643_5585_1_211 e) h

private theorem ec23643_5585_1_589 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23643_5585_1_29 (ec23643_5585_1_416 e) (Nat.add ec23643_5585_1_92 ec23643_5585_1_194) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_250 e) (nat_lit 0) (ec23643_5585_1_41 ec23643_5585_1_0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_5585_1_419 e)) (ec23643_5585_1_420 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_5585_1_419 e) ec23643_5585_1_92 ec23643_5585_1_194 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_5585_1_419 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_358 e) (nat_lit 0) ec23643_5585_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_5585_1_419 e)) (ec23643_5585_1_422 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_5585_1_211 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec23643_5585_1_48 e) ec23643_5585_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 1))).1 (ec23643_5585_1_587 e h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_5585_1_419 e) (ec23643_5585_1_358 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_5585_1_250 e)) ec23643_5585_1_62 ec23643_5585_1_152 (ec23643_5585_1_420 e (nat_lit 1) (ec23643_5585_1_358 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_5585_1_469 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_5585_1_419 e) (ec23643_5585_1_250 e) ec23643_5585_1_103 (nat_lit 2) (ec23643_5585_1_422 e ec23643_5585_1_0 (ec23643_5585_1_250 e) (ec23643_5585_1_363 e) (ec23643_5585_1_421 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 0) (ec23643_5585_1_353 e))))

private theorem ec23643_5585_1_590 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_358 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_5585_1_250 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec23643_5585_1_358 e) (ec23643_5585_1_211 e))) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_5585_1_358 e) (ec23643_5585_1_250 e) Bool.false (nat_lit 2) (nat_lit 1) (ec23643_5585_1_353 e) ((by decide +kernel))).1 (ec23643_5585_1_589 e h)

/-! ## The mobile obstruction -/

private theorem ec23643_11235_1_14 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (Real.exp (@OfNat.ofNat Real (nat_lit 100) (@instOfNatAtLeastTwo Real (nat_lit 100) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 99) (instOfNatNat (nat_lit 99))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 98) (instOfNatNat (nat_lit 98)))))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.Transcendence.Mobile.Config.s (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ @OAI.NumberTheory.Transcendence.Mobile.Layout.large e ec_h0

private theorem ec23643_11235_1_43 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_11235_1_48 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.false Bool.true Bool.false (nat_lit 0)

private theorem ec23643_11235_1_52 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec23643_11235_1_56 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec23643_11235_1_43 (nat_lit 64)

private theorem ec23643_11235_1_90 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false (ec23643_11235_1_54 e)

private theorem ec23643_11235_1_122 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_124 :
    ∀ (b c : Real), @LE.le Real Real.instLE ec23643_11235_1_102 b → @LE.le Real Real.instLE b c → @LE.le Real Real.instLE ec23643_11235_1_102 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_11235_1_102

private theorem ec23643_11235_1_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_136 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_138 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec23643_11235_1_75 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_150 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec23643_11235_1_75), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 s ec23643_11235_1_75 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec23643_11235_1_75

private theorem ec23643_11235_1_205 :
    ∀ (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec23643_11235_1_29 d) ec23643_11235_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_29 d) ec23643_11235_1_63) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec23643_11235_1_29 d) ec23643_11235_1_63

private theorem ec23643_11235_1_211 :
    @LE.le Real Real.instLE ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)

private theorem ec23643_11235_1_275 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_90 e ec23643_11235_1_30 ((by decide +kernel))

private theorem ec23643_11235_1_276 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec23643_11235_1_54 e) → @LE.le Real Real.instLE (ec23643_11235_1_54 e) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_90 e ec23643_11235_1_32 ((by decide +kernel))).2

private theorem ec23643_11235_1_295 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_275 e).2.2.1

private theorem ec23643_11235_1_296 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec23643_11235_1_32 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_276 e).2.1

private theorem ec23643_11235_1_302 :
    ∀ (d : Nat), @Eq Real (ec23643_11235_1_291 d) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_291 d) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec23643_11235_1_291 d)

private theorem ec23643_11235_1_312 :
    And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_11235_1_308)) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_11235_1_308)) ec23643_11235_1_308) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false ec23643_11235_1_308

private theorem ec23643_11235_1_316 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp ec23643_11235_1_308)) ec23643_11235_1_308 :=
  ec23643_11235_1_312.2

private theorem ec23643_11235_1_317 :
    @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp ec23643_11235_1_308) :=
  ec23643_11235_1_312.1

private theorem ec23643_11235_1_354 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Neg.neg Real Real.instNeg (ec23643_11235_1_336 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_336 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L_neg Bool.false (ec23643_11235_1_336 e)

private theorem ec23643_11235_1_382 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec23643_11235_1_369 e))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_11235_1_369 e))) (ec23643_11235_1_369 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_11235_1_369 e)

private theorem ec23643_11235_1_388 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec23643_11235_1_369 e))) (ec23643_11235_1_369 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ (ec23643_11235_1_382 e).2

private theorem ec23643_11235_1_391 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_11235_1_380 e) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_380 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec23643_11235_1_380 e)

private theorem ec23643_11235_1_395 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (y a b c : Real), @Eq Real (ec23643_11235_1_380 e) a → @Eq Real y b → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) a b) c → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_380 e) y) c :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec23643_11235_1_380 e)

private theorem ec23643_11235_1_426 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec23643_11235_1_308) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 100) ec23643_11235_1_63)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec23643_11235_1_308 ec23643_11235_1_63 Bool.false (nat_lit 100) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 100))

private theorem ec23643_11235_1_461 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec23643_11235_1_104 (ec23643_11235_1_339 e)) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec23643_11235_1_104 (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec23643_11235_1_482 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_475 e) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (ec23643_11235_1_475 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec23643_11235_1_475 e)

private theorem ec23643_11235_1_491 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_492 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_47 ec23643_11235_1_459 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_47 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459

private theorem ec23643_11235_1_495 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_11235_1_490

private theorem ec23643_11235_1_500 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_490 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_11235_1_490

private theorem ec23643_11235_1_510 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_45 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_511 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_45 (ec23643_11235_1_486 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_512 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448900) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448900) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448900) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_45 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e)

private theorem ec23643_11235_1_516 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_508 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_508 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_508 e)

private theorem ec23643_11235_1_523 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec23643_11235_1_314) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_54 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec23643_11235_1_314 (ec23643_11235_1_54 e) (ec23643_11235_1_14 e ec_h0) ec23643_11235_1_317

private theorem ec23643_11235_1_527 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) d_1 t :=
  fun (d : Nat) ↦ ec23643_11235_1_136 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_530 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (d : Nat) ↦ ec23643_11235_1_122 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_531 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_75 (ec23643_11235_1_494 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_150 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_536 :
    ∀ (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (d : Nat) ↦ ec23643_11235_1_130 (ec23643_11235_1_494 d)

private theorem ec23643_11235_1_540 :
    ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_532 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_532 d)

private theorem ec23643_11235_1_543 :
    ∀ (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_532 d) (Nat.add k l) (Bool.or s t) :=
  fun (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_532 d)

private theorem ec23643_11235_1_552 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_11235_1_61 (ec23643_11235_1_520 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_61 (ec23643_11235_1_520 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule ec23643_11235_1_61 (ec23643_11235_1_520 e d)

private theorem ec23643_11235_1_554 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_555 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_41 (ec23643_11235_1_541 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_557 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)

private theorem ec23643_11235_1_559 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_556 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_556 e d)

private theorem ec23643_11235_1_565 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_567 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_568 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_73 (ec23643_11235_1_549 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_569 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_67 (ec23643_11235_1_547 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_571 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_572 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_573 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 812) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 812) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 812) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_67 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e)

private theorem ec23643_11235_1_574 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1216) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1216) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1216) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_73 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e)

private theorem ec23643_11235_1_576 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_570 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_570 e)

private theorem ec23643_11235_1_577 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_566 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_566 e)

private theorem ec23643_11235_1_581 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec23643_11235_1_54 e) ec23643_11235_1_32) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ (ec23643_11235_1_276 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_314 (ec23643_11235_1_54 e) ec23643_11235_1_317 (ec23643_11235_1_14 e ec_h0))

private theorem ec23643_11235_1_606 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_607 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_72 (ec23643_11235_1_594 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_609 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_72 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_612 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 78905348) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 78905348) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 78905348) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)

private theorem ec23643_11235_1_614 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_608 e)

private theorem ec23643_11235_1_615 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_616 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_617 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_71 (ec23643_11235_1_597 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_618 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 74448904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 74448904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 74448904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_71 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e)

private theorem ec23643_11235_1_638 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_123 ec23643_11235_1_622 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_639 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_640 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_123 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_641 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622

private theorem ec23643_11235_1_642 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec23643_11235_1_637

private theorem ec23643_11235_1_643 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec23643_11235_1_637

private theorem ec23643_11235_1_644 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_11235_1_637

private theorem ec23643_11235_1_645 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.add k l) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec23643_11235_1_637

private theorem ec23643_11235_1_646 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec23643_11235_1_637 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec23643_11235_1_637

private theorem ec23643_11235_1_647 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec23643_11235_1_637 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec23643_11235_1_637

private theorem ec23643_11235_1_648 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) ec23643_11235_1_63 ec23643_11235_1_132 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_11235_1_63) (Nat.mul n ec23643_11235_1_132) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_608 e) ec23643_11235_1_63 ec23643_11235_1_132

private theorem ec23643_11235_1_653 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_656 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_657 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_115 (ec23643_11235_1_629 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_659 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_115 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)

private theorem ec23643_11235_1_660 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_148 (ec23643_11235_1_631 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_661 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_663 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_664 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_665 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_666 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_667 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_148 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_668 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 744491600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 744491600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 744491600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)

private theorem ec23643_11235_1_670 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_655 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_672 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_655 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_655 e)

private theorem ec23643_11235_1_673 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_674 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_675 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_676 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_678 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_679 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_669 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_669 e)

private theorem ec23643_11235_1_683 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_684 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_685 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_129 (ec23643_11235_1_658 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_686 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_129 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)

private theorem ec23643_11235_1_689 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_690 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_692 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_693 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_694 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_695 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_687 e)

private theorem ec23643_11235_1_697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_25 ec23643_11235_1_172 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492

private theorem ec23643_11235_1_700 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) ec23643_11235_1_63 ec23643_11235_1_209 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_687 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec23643_11235_1_63) (Nat.mul n ec23643_11235_1_209) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_693 e ec23643_11235_1_63 ec23643_11235_1_209

private theorem ec23643_11235_1_702 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_703 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_40 (ec23643_11235_1_699 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_704 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)

private theorem ec23643_11235_1_705 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_701 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_701 e d)

private theorem ec23643_11235_1_706 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_13 ec23643_11235_1_185 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e)

private theorem ec23643_11235_1_710 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_136 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_711 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_122 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_712 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_75 (ec23643_11235_1_707 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_150 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_714 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_130 (ec23643_11235_1_707 e d)

private theorem ec23643_11235_1_716 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_46 (ec23643_11235_1_313 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_527 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)

private theorem ec23643_11235_1_721 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_722 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_139 (ec23643_11235_1_715 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_724 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_725 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)

private theorem ec23643_11235_1_726 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_727 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_728 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_729 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_723 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_723 e d)

private theorem ec23643_11235_1_732 :
    @LE.le Real Real.instLE ec23643_11235_1_102 ec23643_11235_1_330 :=
  ec23643_11235_1_124 ec23643_11235_1_308 ec23643_11235_1_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_11235_1_308 ec23643_11235_1_102 ec23643_11235_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_316)

private theorem ec23643_11235_1_733 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 ec23643_11235_1_208 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 (ec23643_11235_1_465 e d) ec23643_11235_1_208 (ec23643_11235_1_555 e d)

private theorem ec23643_11235_1_736 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_49 (ec23643_11235_1_483 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_567 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e)

private theorem ec23643_11235_1_737 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_50 (ec23643_11235_1_352 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_571 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)

private theorem ec23643_11235_1_746 :
    ∀ (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_494 d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (d : Nat) ↦ ec23643_11235_1_527 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)

private theorem ec23643_11235_1_750 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_36 (ec23643_11235_1_470 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_612 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e)

private theorem ec23643_11235_1_751 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_33 (ec23643_11235_1_485 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_616 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)

private theorem ec23643_11235_1_755 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_11235_1_102 (ec23643_11235_1_111 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_124 ec23643_11235_1_330 (ec23643_11235_1_111 e) ec23643_11235_1_732 (ec23643_11235_1_523 e ec_h0)

private theorem ec23643_11235_1_756 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_283 (ec23643_11235_1_752 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_758 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_759 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_760 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)

private theorem ec23643_11235_1_762 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_764 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_765 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_766 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_767 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_761 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_768 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_769 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_761 e d)

private theorem ec23643_11235_1_772 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_79 ec23643_11235_1_524 :=
  ec23643_11235_1_641 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638

private theorem ec23643_11235_1_773 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) ec23643_11235_1_19 ec23643_11235_1_175 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_571 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e)

private theorem ec23643_11235_1_775 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_89 ec23643_11235_1_525 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)

private theorem ec23643_11235_1_776 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) ec23643_11235_1_8 ec23643_11235_1_193 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_567 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)

private theorem ec23643_11235_1_777 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_78 ec23643_11235_1_526 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)

private theorem ec23643_11235_1_780 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_85 (ec23643_11235_1_582 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)

private theorem ec23643_11235_1_782 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_328 (ec23643_11235_1_779 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_783 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_328 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_785 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) d t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_786 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47600) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47600) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47600) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)

private theorem ec23643_11235_1_787 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_788 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_789 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_790 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_791 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_792 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_793 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_794 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_795 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_784 e) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_784 e)

private theorem ec23643_11235_1_796 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) ec23643_11235_1_4 ec23643_11235_1_176 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_612 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)

private theorem ec23643_11235_1_797 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) ec23643_11235_1_18 ec23643_11235_1_187 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_616 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)

private theorem ec23643_11235_1_799 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_590 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_520 e d) (ec23643_11235_1_590 e d) (ec23643_11235_1_703 e d)

private theorem ec23643_11235_1_801 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_38 ec23643_11235_1_348 :=
  ec23643_11235_1_641 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772

private theorem ec23643_11235_1_803 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_46 (ec23643_11235_1_610 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_710 e d ec23643_11235_1_46 (ec23643_11235_1_520 e d) (ec23643_11235_1_610 e d) (ec23643_11235_1_712 e d)

private theorem ec23643_11235_1_804 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_72 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_606 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_11235_1_796 e)

private theorem ec23643_11235_1_805 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_35 ec23643_11235_1_349 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e)

private theorem ec23643_11235_1_806 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_42 ec23643_11235_1_347 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e)

private theorem ec23643_11235_1_808 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_86 (ec23643_11235_1_628 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_86 (ec23643_11235_1_520 e d) (ec23643_11235_1_628 e d) (ec23643_11235_1_722 e d)

private theorem ec23643_11235_1_810 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_811 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_366 (ec23643_11235_1_807 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_812 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_366 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_814 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 963362762505407623646517600) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 963362762505407623646517600) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 963362762505407623646517600) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) d_1 t :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)

private theorem ec23643_11235_1_815 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_816 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_817 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_818 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_819 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_820 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_821 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_822 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_823 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_813 e d)

private theorem ec23643_11235_1_824 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_39 ec23643_11235_1_457 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)

private theorem ec23643_11235_1_825 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 ec23643_11235_1_20 ec23643_11235_1_204 :=
  ec23643_11235_1_641 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801

private theorem ec23643_11235_1_827 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) ec23643_11235_1_16 ec23643_11235_1_183 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_653 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)

private theorem ec23643_11235_1_828 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) ec23643_11235_1_11 ec23643_11235_1_165 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_668 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)

private theorem ec23643_11235_1_829 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_123 (nat_lit 1)) :=
  ec23643_11235_1_639 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec23643_11235_1_825

private theorem ec23643_11235_1_830 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) ec23643_11235_1_15 ec23643_11235_1_194 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_684 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e)

private theorem ec23643_11235_1_831 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_710 e d ec23643_11235_1_26 (ec23643_11235_1_563 e d) ec23643_11235_1_180 (ec23643_11235_1_803 e d)

private theorem ec23643_11235_1_832 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_115 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_659 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_11235_1_827 e)

private theorem ec23643_11235_1_833 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_148 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_661 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 744491600)) (ec23643_11235_1_828 e)

private theorem ec23643_11235_1_834 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_31 (ec23643_11235_1_488 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_31 (ec23643_11235_1_465 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_808 e d)

private theorem ec23643_11235_1_835 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_129 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_686 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8400)) (ec23643_11235_1_830 e)

private theorem ec23643_11235_1_836 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_266 (ec23643_11235_1_744 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)

private theorem ec23643_11235_1_837 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (ec23643_11235_1_291 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 ec23643_11235_1_266) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)

private theorem ec23643_11235_1_838 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 ec23643_11235_1_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_721 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)

private theorem ec23643_11235_1_839 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_1 (ec23643_11235_1_430 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_725 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)

private theorem ec23643_11235_1_840 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_309 (ec23643_11235_1_754 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)

private theorem ec23643_11235_1_841 :
    @LT.lt Real Real.instLT ec23643_11235_1_344 ec23643_11235_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 680) ec23643_11235_1_47 ec23643_11235_1_459 (Nat.add ec23643_11235_1_163 ec23643_11235_1_135) ec23643_11235_1_344 ec23643_11235_1_108 (Nat.mul (nat_lit 10) ec23643_11235_1_147) (Nat.mul (nat_lit 7) ec23643_11235_1_77) (ec23643_11235_1_495 ec23643_11235_1_318 ec23643_11235_1_147 (nat_lit 10) (ec23643_11235_1_493 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492)) (ec23643_11235_1_500 ec23643_11235_1_63 ec23643_11235_1_77 (nat_lit 7) (ec23643_11235_1_491 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_11235_1_697)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec23643_11235_1_490 ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_163 ec23643_11235_1_135 (ec23643_11235_1_500 ec23643_11235_1_318 ec23643_11235_1_119 (nat_lit 100) (ec23643_11235_1_491 ec23643_11235_1_25 ec23643_11235_1_318 ec23643_11235_1_172 ec23643_11235_1_492)) (ec23643_11235_1_495 ec23643_11235_1_63 ec23643_11235_1_82 (nat_lit 70) (ec23643_11235_1_493 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec23643_11235_1_697)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2)

private theorem ec23643_11235_1_842 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_223 (ec23643_11235_1_739 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d)

private theorem ec23643_11235_1_843 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_333 (ec23643_11235_1_800 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d)

private theorem ec23643_11235_1_844 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_281 (ec23643_11235_1_749 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)

private theorem ec23643_11235_1_845 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_202 (ec23643_11235_1_720 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)

private theorem ec23643_11235_1_846 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_114 (ec23643_11235_1_688 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d)

private theorem ec23643_11235_1_847 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_256 (ec23643_11235_1_735 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)

private theorem ec23643_11235_1_848 :
    ∀ (d : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) :=
  fun (d : Nat) ↦ ec23643_11235_1_138 (ec23643_11235_1_494 d) (Nat.add ec23643_11235_1_249 ec23643_11235_1_502) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) (nat_lit 0) ec23643_11235_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_532 d)) (ec23643_11235_1_536 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_543 d ec23643_11235_1_249 ec23643_11235_1_502 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_532 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_29 d) (nat_lit 0) ec23643_11235_1_166 (ec23643_11235_1_540 d) (ec23643_11235_1_530 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules d).1) (ec23643_11235_1_543 d ec23643_11235_1_206 ec23643_11235_1_451 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_532 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_134 (ec23643_11235_1_540 d) (ec23643_11235_1_530 d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_746 d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_532 d) (ec23643_11235_1_184 d) (ec23643_11235_1_291 d) ec23643_11235_1_323 ec23643_11235_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec23643_11235_1_532 d) (ec23643_11235_1_29 d) ec23643_11235_1_63 ec23643_11235_1_191 ec23643_11235_1_140 (ec23643_11235_1_536 d ec23643_11235_1_26 (ec23643_11235_1_29 d) ec23643_11235_1_180 (ec23643_11235_1_716 d)) (ec23643_11235_1_536 d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_746 d))) (ec23643_11235_1_530 d ec23643_11235_1_46 (ec23643_11235_1_291 d) (ec23643_11235_1_313 d) (ec23643_11235_1_531 d)) (ec23643_11235_1_205 d))))

private theorem ec23643_11235_1_849 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_326 (ec23643_11235_1_798 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)

private theorem ec23643_11235_1_850 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_66 (ec23643_11235_1_623 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d)

private theorem ec23643_11235_1_851 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_245 (ec23643_11235_1_708 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)

private theorem ec23643_11235_1_852 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE ec23643_11235_1_99 (ec23643_11235_1_357 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1216) ec23643_11235_1_73 (ec23643_11235_1_549 e) (Nat.add ec23643_11235_1_371 ec23643_11235_1_373) ec23643_11235_1_99 (ec23643_11235_1_357 e) (Nat.mul (nat_lit 300) ec23643_11235_1_142) (ec23643_11235_1_97 ec23643_11235_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_570 e) ec23643_11235_1_63 ec23643_11235_1_142 (nat_lit 300) (ec23643_11235_1_574 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_11235_1_773 e))) (ec23643_11235_1_565 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_570 e) ec23643_11235_1_371 ec23643_11235_1_373 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_570 e) ec23643_11235_1_334 Bool.false (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_570 e) ec23643_11235_1_102 (ec23643_11235_1_111 e) ec23643_11235_1_188 ec23643_11235_1_164 (ec23643_11235_1_576 e ec23643_11235_1_63 ec23643_11235_1_149 (nat_lit 100) (ec23643_11235_1_565 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1216)) (ec23643_11235_1_773 e))) (ec23643_11235_1_574 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e)) (ec23643_11235_1_755 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_570 e) (ec23643_11235_1_154 e) (ec23643_11235_1_357 e) ec23643_11235_1_217 ec23643_11235_1_224 (ec23643_11235_1_576 e (ec23643_11235_1_111 e) ec23643_11235_1_207 (nat_lit 3) (ec23643_11235_1_565 e ec23643_11235_1_19 (ec23643_11235_1_111 e) ec23643_11235_1_175 (ec23643_11235_1_737 e))) (ec23643_11235_1_574 e ec23643_11235_1_50 (ec23643_11235_1_357 e) (ec23643_11235_1_352 e) (ec23643_11235_1_568 e)) (ec23643_11235_1_295 e)))

private theorem ec23643_11235_1_853 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_51 (ec23643_11235_1_586 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)

private theorem ec23643_11235_1_854 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_6 ec23643_11235_1_169 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_758 e d ec23643_11235_1_6 (ec23643_11235_1_528 e d) ec23643_11235_1_169 (ec23643_11235_1_853 e d)

private theorem ec23643_11235_1_855 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_171 (ec23643_11235_1_671 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)

private theorem ec23643_11235_1_856 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (ec23643_11235_1_464 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 ec23643_11235_1_307) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_810 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)

private theorem ec23643_11235_1_857 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_307 (ec23643_11235_1_781 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)

private theorem ec23643_11235_1_858 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700135440)) (ec23643_11235_1_854 e d)

private theorem ec23643_11235_1_859 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_146 (ec23643_11235_1_619 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e)

private theorem ec23643_11235_1_860 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) (ec23643_11235_1_111 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 ec23643_11235_1_146) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e)

private theorem ec23643_11235_1_861 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_289 (ec23643_11235_1_763 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)

private theorem ec23643_11235_1_862 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_87 ec23643_11235_1_505 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)

private theorem ec23643_11235_1_863 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) ec23643_11235_1_318 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 ec23643_11235_1_34) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e)

private theorem ec23643_11235_1_864 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_34 ec23643_11235_1_315 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e)

private theorem ec23643_11235_1_865 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_254 (ec23643_11235_1_748 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d)

private theorem ec23643_11235_1_866 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) ec23643_11235_1_7 ec23643_11235_1_189 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_785 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)

private theorem ec23643_11235_1_867 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_328 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_786 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47600)) (ec23643_11235_1_866 e)

private theorem ec23643_11235_1_868 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_246 (ec23643_11235_1_738 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d)

private theorem ec23643_11235_1_869 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_186 (ec23643_11235_1_719 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d)

private theorem ec23643_11235_1_870 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_118 (ec23643_11235_1_691 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d)

private theorem ec23643_11235_1_871 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_84 (ec23643_11235_1_624 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)

private theorem ec23643_11235_1_872 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_37 (ec23643_11235_1_591 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)

private theorem ec23643_11235_1_873 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) ec23643_11235_1_12 ec23643_11235_1_198 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_814 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d)

private theorem ec23643_11235_1_874 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) ec23643_11235_1_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_366 (nat_lit 1)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_810 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 963362762505407623646517600)) (ec23643_11235_1_873 e d)

private theorem ec23643_11235_1_875 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_369 e) ec23643_11235_1_116 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 74448904) ec23643_11235_1_71 (ec23643_11235_1_597 e) (Nat.add ec23643_11235_1_360 ec23643_11235_1_367) (ec23643_11235_1_369 e) ec23643_11235_1_116 (ec23643_11235_1_103 ec23643_11235_1_18) ec23643_11235_1_174 (ec23643_11235_1_615 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_11235_1_613 e) ec23643_11235_1_106 ec23643_11235_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_613 e) ec23643_11235_1_63 ec23643_11235_1_137 (nat_lit 18612224) (ec23643_11235_1_615 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448904)) (ec23643_11235_1_797 e)))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_613 e) ec23643_11235_1_360 ec23643_11235_1_367 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_613 e) ec23643_11235_1_106 (ec23643_11235_1_336 e) ec23643_11235_1_179 ec23643_11235_1_232 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_613 e) ec23643_11235_1_63 ec23643_11235_1_121 (nat_lit 18612224) (ec23643_11235_1_618 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448904)) (ec23643_11235_1_797 e))) (ec23643_11235_1_615 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 78905348) ec23643_11235_1_72 (ec23643_11235_1_594 e) (Nat.add ec23643_11235_1_392 ec23643_11235_1_471) ec23643_11235_1_106 (ec23643_11235_1_336 e) (Nat.mul (nat_lit 18612224) ec23643_11235_1_132) (ec23643_11235_1_96 ec23643_11235_1_4) (ec23643_11235_1_648 e (nat_lit 18612224) (ec23643_11235_1_804 e)) (ec23643_11235_1_609 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_608 e) ec23643_11235_1_392 ec23643_11235_1_471 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_608 e) ec23643_11235_1_356 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_608 e) ec23643_11235_1_99 (ec23643_11235_1_357 e) ec23643_11235_1_192 ec23643_11235_1_215 (ec23643_11235_1_614 e ec23643_11235_1_63 ec23643_11235_1_113 (nat_lit 300) (ec23643_11235_1_609 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 78905348)) (ec23643_11235_1_796 e))) (ec23643_11235_1_606 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e)) (ec23643_11235_1_852 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_608 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_11235_1_357 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_336 e) ec23643_11235_1_95) ec23643_11235_1_252 ec23643_11235_1_337 (ec23643_11235_1_614 e (ec23643_11235_1_357 e) ec23643_11235_1_231 (nat_lit 65536) (ec23643_11235_1_609 e ec23643_11235_1_36 (ec23643_11235_1_357 e) (ec23643_11235_1_470 e) (ec23643_11235_1_607 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_608 e) (ec23643_11235_1_336 e) ec23643_11235_1_95 ec23643_11235_1_173 ec23643_11235_1_199 (ec23643_11235_1_606 e ec23643_11235_1_4 (ec23643_11235_1_336 e) ec23643_11235_1_176 (ec23643_11235_1_750 e)) (ec23643_11235_1_648 e (nat_lit 1048576) (ec23643_11235_1_804 e))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_11235_1_336 e)).2.1 ((ec23643_11235_1_275 e).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec23643_11235_1_22 e)).1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_613 e) (ec23643_11235_1_369 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec23643_11235_1_336 e)) ec23643_11235_1_195 ec23643_11235_1_222 (ec23643_11235_1_618 e ec23643_11235_1_18 (ec23643_11235_1_369 e) ec23643_11235_1_187 (ec23643_11235_1_751 e)) (ec23643_11235_1_618 e ec23643_11235_1_33 (ec23643_11235_1_336 e) (ec23643_11235_1_485 e) (ec23643_11235_1_617 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec23643_11235_1_336 e))))

private theorem ec23643_11235_1_876 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LE.le Real Real.instLE (ec23643_11235_1_393 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_476 e) ec23643_11235_1_345) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_432 ec23643_11235_1_595) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_793 e (ec23643_11235_1_393 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_476 e) ec23643_11235_1_345) ec23643_11235_1_432 ec23643_11235_1_595 (ec23643_11235_1_783 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)) (ec23643_11235_1_791 e (ec23643_11235_1_476 e) ec23643_11235_1_345 ec23643_11235_1_479 ec23643_11235_1_403 (ec23643_11235_1_786 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)) (ec23643_11235_1_790 e ec23643_11235_1_318 ec23643_11235_1_383 (nat_lit 8) (ec23643_11235_1_863 e)))

private theorem ec23643_11235_1_877 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_537) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_788 e ec23643_11235_1_537 Bool.false (nat_lit 99) (ec23643_11235_1_795 e ec23643_11235_1_28 ec23643_11235_1_318 ec23643_11235_1_358 ec23643_11235_1_383 (ec23643_11235_1_783 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)) (ec23643_11235_1_863 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))

private theorem ec23643_11235_1_878 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_120 ec23643_11235_1_141) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_516 e (ec23643_11235_1_369 e) ec23643_11235_1_116 ec23643_11235_1_120 ec23643_11235_1_141 (ec23643_11235_1_510 e ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_508 e) ec23643_11235_1_63 ec23643_11235_1_70 (nat_lit 18612224) (ec23643_11235_1_510 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448900)) (ec23643_11235_1_706 e))) (ec23643_11235_1_875 e ec_h0)

private theorem ec23643_11235_1_879 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) ec23643_11235_1_314 ec23643_11235_1_473 → @LT.lt Real Real.instLT ec23643_11235_1_98 ec23643_11235_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_98 ec23643_11235_1_314 ec23643_11235_1_398 ec23643_11235_1_473 (ec23643_11235_1_822 e d ec23643_11235_1_63 ec23643_11235_1_376 (nat_lit 18446744073709551616) (ec23643_11235_1_812 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 963362762505407623646517600)) (ec23643_11235_1_873 e d)))

private theorem ec23643_11235_1_880 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (Nat.add (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (Nat.mul (Nat.succ n) (Nat.add (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_370 ec23643_11235_1_254))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) (ec23643_11235_1_370 ec23643_11235_1_254) (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_812 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d)) (ec23643_11235_1_822 e d (ec23643_11235_1_464 e) ec23643_11235_1_498 (nat_lit 256) (ec23643_11235_1_812 e d ec23643_11235_1_307 (ec23643_11235_1_464 e) (ec23643_11235_1_781 e d) (ec23643_11235_1_849 e d)))

private theorem ec23643_11235_1_881 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (Nat.add (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) (Nat.mul (Nat.succ (nat_lit 99)) (Nat.add (Nat.mul (nat_lit 256) ec23643_11235_1_498) (ec23643_11235_1_370 ec23643_11235_1_254))))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_880 e d (nat_lit 99)

private theorem ec23643_11235_1_882 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) s → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_881 e d ((by decide +kernel))

private theorem ec23643_11235_1_883 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 963362762505407623646517600) ec23643_11235_1_366 (ec23643_11235_1_807 e d)) (Nat.add ec23643_11235_1_802 ec23643_11235_1_826) Bool.true → @LE.le Real Real.instLE (ec23643_11235_1_384 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_882 e d Bool.true

private theorem ec23643_11235_1_884 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) ec23643_11235_1_213 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_508 e) ec23643_11235_1_311 ec23643_11235_1_213 Bool.true Bool.true (ec23643_11235_1_878 e ec_h0)

private theorem ec23643_11235_1_885 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_386 ec23643_11235_1_544) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_767 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec23643_11235_1_306 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_291 d) ec23643_11235_1_95) ec23643_11235_1_386 ec23643_11235_1_544 (ec23643_11235_1_764 e d (ec23643_11235_1_306 d) ec23643_11235_1_368 (nat_lit 65536) (ec23643_11235_1_759 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d))) (ec23643_11235_1_766 e d (ec23643_11235_1_291 d) ec23643_11235_1_95 ec23643_11235_1_437 ec23643_11235_1_324 (ec23643_11235_1_837 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_761 e d) ec23643_11235_1_63 ec23643_11235_1_310 (nat_lit 1048576) (ec23643_11235_1_858 e d))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec23643_11235_1_291 d)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_291 d) (ec23643_11235_1_848 d)))

private theorem ec23643_11235_1_886 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 240840690626351905898495929)) ec23643_11235_1_407) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_407 Bool.true (nat_lit 240840690626351905898495929) (ec23643_11235_1_819 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_381 (ec23643_11235_1_823 e d) (ec23643_11235_1_874 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)

private theorem ec23643_11235_1_887 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_508 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_884 e ec_h0 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_508 e) ec23643_11235_1_125 Bool.true (nat_lit 18612223) (ec23643_11235_1_516 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_80 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_508 e)) (ec23643_11235_1_512 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 74448900)) (ec23643_11235_1_706 e)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec23643_11235_1_888 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_743 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_548 ec23643_11235_1_743) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_548 ec23643_11235_1_743 Bool.false Bool.false (ec23643_11235_1_877 e)

private theorem ec23643_11235_1_889 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @LT.lt Real Real.instLT ec23643_11235_1_346 ec23643_11235_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_396 ec23643_11235_1_361) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_787 e ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_396 ec23643_11235_1_361 (ec23643_11235_1_792 e ec23643_11235_1_318 ec23643_11235_1_378 (nat_lit 100) (ec23643_11235_1_783 e ec23643_11235_1_34 ec23643_11235_1_318 ec23643_11235_1_315 (ec23643_11235_1_862 e))) (ec23643_11235_1_790 e ec23643_11235_1_63 ec23643_11235_1_335 (nat_lit 70) (ec23643_11235_1_867 e))

private theorem ec23643_11235_1_890 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_396 ec23643_11235_1_361) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_889 e OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec23643_11235_1_891 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), @Eq Real (ec23643_11235_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_362 e) ec23643_11235_1_28) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_480 ec23643_11235_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_795 e (ec23643_11235_1_476 e) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_362 e) ec23643_11235_1_28) ec23643_11235_1_480 ec23643_11235_1_545 (ec23643_11235_1_783 e ec23643_11235_1_309 (ec23643_11235_1_476 e) (ec23643_11235_1_754 e) (ec23643_11235_1_782 e)) (ec23643_11235_1_791 e (ec23643_11235_1_362 e) ec23643_11235_1_28 ec23643_11235_1_409 ec23643_11235_1_365 (ec23643_11235_1_786 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)) (ec23643_11235_1_786 e ec23643_11235_1_7 ec23643_11235_1_28 ec23643_11235_1_189 (ec23643_11235_1_864 e)))

private theorem ec23643_11235_1_892 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_384 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 74448900) ec23643_11235_1_45 (ec23643_11235_1_486 e) (Nat.add ec23643_11235_1_311 ec23643_11235_1_213) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_384 e) (nat_lit 0) ec23643_11235_1_131 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_508 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec23643_11235_1_508 e) (ec23643_11235_1_369 e) ec23643_11235_1_131 (ec23643_11235_1_512 e ec23643_11235_1_13 (ec23643_11235_1_369 e) ec23643_11235_1_185 (ec23643_11235_1_511 e))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_887 e ec_h0)

private theorem ec23643_11235_1_893 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_480 ec23643_11235_1_545) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_891 e ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.false (ec23643_11235_1_464 e) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 1) (ec23643_11235_1_461 e) ((by decide +kernel))).1 (ec23643_11235_1_581 e ec_h0))

private theorem ec23643_11235_1_894 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec23643_11235_1_369 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false ec23643_11235_1_63)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) ec23643_11235_1_63) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_48 (nat_lit 64) (ec23643_11235_1_369 e) ec23643_11235_1_63 (ec23643_11235_1_892 e ec_h0)

private theorem ec23643_11235_1_895 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_287 ec23643_11235_1_228) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_679 e (ec23643_11235_1_401 e) ec23643_11235_1_116 ec23643_11235_1_287 ec23643_11235_1_228 (ec23643_11235_1_667 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)) (ec23643_11235_1_676 e ec23643_11235_1_63 ec23643_11235_1_170 (nat_lit 18612224) (ec23643_11235_1_667 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 744491600)) (ec23643_11235_1_828 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) (ec23643_11235_1_388 e)) (ec23643_11235_1_875 e ec_h0))

private theorem ec23643_11235_1_896 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.true (ec23643_11235_1_369 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec23643_11235_1_464 e))) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_369 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 8) (ec23643_11235_1_464 e)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_48 (nat_lit 8) (ec23643_11235_1_369 e) (ec23643_11235_1_464 e) (ec23643_11235_1_892 e ec_h0)

private theorem ec23643_11235_1_897 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_687 e) (Nat.add ec23643_11235_1_579 ec23643_11235_1_509) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_694 e ec23643_11235_1_579 ec23643_11235_1_509 Bool.true Bool.true (ec23643_11235_1_694 e ec23643_11235_1_441 ec23643_11235_1_428 Bool.false Bool.true (ec23643_11235_1_692 e ec23643_11235_1_414 Bool.false (nat_lit 9) (ec23643_11235_1_690 e ec23643_11235_1_330 ec23643_11235_1_102 ec23643_11235_1_293 ec23643_11235_1_240 (ec23643_11235_1_683 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)) (ec23643_11235_1_700 e (nat_lit 100) (ec23643_11235_1_835 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23643_11235_1_330 ec23643_11235_1_308 ec23643_11235_1_316) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec23643_11235_1_308 ec23643_11235_1_102 ec23643_11235_1_426)))) (ec23643_11235_1_692 e ec23643_11235_1_406 Bool.true (nat_lit 7) (ec23643_11235_1_695 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_259 ec23643_11235_1_220 (ec23643_11235_1_689 e ec23643_11235_1_318 ec23643_11235_1_250 (nat_lit 10) (ec23643_11235_1_683 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e))) (ec23643_11235_1_700 e (nat_lit 7) (ec23643_11235_1_835 e)) ec23643_11235_1_841))) (ec23643_11235_1_694 e ec23643_11235_1_431 ec23643_11235_1_273 Bool.false Bool.true (ec23643_11235_1_692 e ec23643_11235_1_402 Bool.false (nat_lit 9) (ec23643_11235_1_690 e ec23643_11235_1_92 (ec23643_11235_1_362 e) ec23643_11235_1_243 ec23643_11235_1_264 (ec23643_11235_1_689 e ec23643_11235_1_63 ec23643_11235_1_181 (nat_lit 200) (ec23643_11235_1_683 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8400)) (ec23643_11235_1_830 e))) (ec23643_11235_1_686 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 812) ec23643_11235_1_67 (ec23643_11235_1_547 e) (Nat.add ec23643_11235_1_394 ec23643_11235_1_374) ec23643_11235_1_92 (ec23643_11235_1_362 e) (Nat.mul (nat_lit 200) ec23643_11235_1_127) (ec23643_11235_1_107 ec23643_11235_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_566 e) ec23643_11235_1_63 ec23643_11235_1_127 (nat_lit 200) (ec23643_11235_1_572 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_11235_1_776 e))) (ec23643_11235_1_573 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_566 e) ec23643_11235_1_394 ec23643_11235_1_374 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_566 e) ec23643_11235_1_363 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_566 e) ec23643_11235_1_102 (ec23643_11235_1_111 e) ec23643_11235_1_178 ec23643_11235_1_221 (ec23643_11235_1_577 e ec23643_11235_1_63 ec23643_11235_1_143 (nat_lit 100) (ec23643_11235_1_573 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 812)) (ec23643_11235_1_776 e))) (ec23643_11235_1_572 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e)) (ec23643_11235_1_755 e ec_h0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_566 e) (ec23643_11235_1_159 e) (ec23643_11235_1_362 e) ec23643_11235_1_253 ec23643_11235_1_201 (ec23643_11235_1_577 e (ec23643_11235_1_111 e) ec23643_11235_1_225 (nat_lit 2) (ec23643_11235_1_573 e ec23643_11235_1_49 (ec23643_11235_1_111 e) (ec23643_11235_1_483 e) (ec23643_11235_1_569 e))) (ec23643_11235_1_572 e ec23643_11235_1_8 (ec23643_11235_1_362 e) ec23643_11235_1_193 (ec23643_11235_1_736 e)) (ec23643_11235_1_296 e)))))) (ec23643_11235_1_692 e ec23643_11235_1_239 Bool.true (nat_lit 943) (ec23643_11235_1_695 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_209 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_687 e)) (ec23643_11235_1_835 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec23643_11235_1_898 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_429 (ec23643_11235_1_393 e) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98) (ec23643_11235_1_393 e) ec23643_11235_1_429 (ec23643_11235_1_894 e ec_h0)

private theorem ec23643_11235_1_899 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_427 ec23643_11235_1_456) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_427 ec23643_11235_1_456 Bool.true Bool.false (ec23643_11235_1_886 e d)

private theorem ec23643_11235_1_900 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.mul (Nat.succ (nat_lit 9)) ec23643_11235_1_423) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_678 e ec23643_11235_1_423 Bool.true (nat_lit 9) (ec23643_11235_1_895 e ec_h0)

private theorem ec23643_11235_1_901 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 8)) ec23643_11235_1_546) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_788 e ec23643_11235_1_546 Bool.true (nat_lit 8) (ec23643_11235_1_890 e)

private theorem ec23643_11235_1_902 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) ec23643_11235_1_443 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_445 ec23643_11235_1_443) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_673 e ec23643_11235_1_445 ec23643_11235_1_443 Bool.true Bool.true (ec23643_11235_1_900 e ec_h0)

private theorem ec23643_11235_1_903 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_429 (ec23643_11235_1_393 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 14640) ec23643_11235_1_115 (ec23643_11235_1_629 e) (Nat.add ec23643_11235_1_534 ec23643_11235_1_522) ec23643_11235_1_429 (ec23643_11235_1_393 e) (Nat.add ec23643_11235_1_234 ec23643_11235_1_290) (ec23643_11235_1_158 ec23643_11235_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_655 e) ec23643_11235_1_101 ec23643_11235_1_342 ec23643_11235_1_234 ec23643_11235_1_290 (ec23643_11235_1_659 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)) (ec23643_11235_1_663 e ec23643_11235_1_318 ec23643_11235_1_270 (nat_lit 64) (ec23643_11235_1_659 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e)))) (ec23643_11235_1_656 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_665 e ec23643_11235_1_534 ec23643_11235_1_522 Bool.true Bool.true (ec23643_11235_1_665 e ec23643_11235_1_303 ec23643_11235_1_448 Bool.false Bool.true (ec23643_11235_1_664 e ec23643_11235_1_269 Bool.false (nat_lit 9) (ec23643_11235_1_666 e ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_237 (nat_lit 0) (ec23643_11235_1_656 e ec23643_11235_1_16 ec23643_11235_1_101 ec23643_11235_1_183 (ec23643_11235_1_805 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_655 e)) ec23643_11235_1_211)) (ec23643_11235_1_664 e ec23643_11235_1_424 Bool.true (nat_lit 63) (ec23643_11235_1_670 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_280 ec23643_11235_1_235 (ec23643_11235_1_672 e ec23643_11235_1_318 ec23643_11235_1_251 (nat_lit 10) (ec23643_11235_1_656 e ec23643_11235_1_35 ec23643_11235_1_318 ec23643_11235_1_349 (ec23643_11235_1_775 e))) (ec23643_11235_1_663 e ec23643_11235_1_63 ec23643_11235_1_168 (nat_lit 7) (ec23643_11235_1_832 e)) ec23643_11235_1_841))) (ec23643_11235_1_665 e ec23643_11235_1_446 ec23643_11235_1_271 Bool.false Bool.true (ec23643_11235_1_664 e ec23643_11235_1_415 Bool.false (nat_lit 9) (ec23643_11235_1_666 e ec23643_11235_1_99 (ec23643_11235_1_393 e) ec23643_11235_1_229 ec23643_11235_1_288 (ec23643_11235_1_672 e ec23643_11235_1_63 ec23643_11235_1_177 (nat_lit 300) (ec23643_11235_1_656 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14640)) (ec23643_11235_1_827 e))) (ec23643_11235_1_659 e ec23643_11235_1_89 (ec23643_11235_1_393 e) ec23643_11235_1_525 (ec23643_11235_1_657 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec23643_11235_1_99 (ec23643_11235_1_357 e) (ec23643_11235_1_393 e) (ec23643_11235_1_852 e ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec23643_11235_1_393 e) (ec23643_11235_1_357 e) (ec23643_11235_1_354 e))))) (ec23643_11235_1_664 e ec23643_11235_1_247 Bool.true (nat_lit 2551) (ec23643_11235_1_670 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_655 e)) (ec23643_11235_1_832 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))

private theorem ec23643_11235_1_904 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_649) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_788 e ec23643_11235_1_649 Bool.false (nat_lit 99) (ec23643_11235_1_893 e ec_h0)

private theorem ec23643_11235_1_905 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_627 ec23643_11235_1_553) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_627 ec23643_11235_1_553 Bool.false Bool.false (ec23643_11235_1_768 e d ec23643_11235_1_625 Bool.false (nat_lit 1) (ec23643_11235_1_765 e d (ec23643_11235_1_291 d) (ec23643_11235_1_184 d) ec23643_11235_1_438 ec23643_11235_1_519 (ec23643_11235_1_759 e d ec23643_11235_1_266 (ec23643_11235_1_291 d) (ec23643_11235_1_744 e d) (ec23643_11235_1_756 e d)) (ec23643_11235_1_766 e d (ec23643_11235_1_29 d) ec23643_11235_1_63 ec23643_11235_1_420 ec23643_11235_1_310 (ec23643_11235_1_760 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d)) (ec23643_11235_1_858 e d)) (ec23643_11235_1_205 d))) (ec23643_11235_1_768 e d ec23643_11235_1_550 Bool.false (nat_lit 65535) (ec23643_11235_1_765 e d (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_377 ec23643_11235_1_405 (ec23643_11235_1_759 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d)) (ec23643_11235_1_760 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)) (ec23643_11235_1_388 e)))

private theorem ec23643_11235_1_906 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_718 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_551 ec23643_11235_1_718) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_551 ec23643_11235_1_718 Bool.true Bool.false (ec23643_11235_1_901 e)

private theorem ec23643_11235_1_907 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_682 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_652 ec23643_11235_1_682) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_652 ec23643_11235_1_682 Bool.false Bool.false (ec23643_11235_1_904 e ec_h0)

private theorem ec23643_11235_1_908 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_454 ec23643_11235_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_815 e d (ec23643_11235_1_401 e) (ec23643_11235_1_369 e) ec23643_11235_1_454 ec23643_11235_1_481 (ec23643_11235_1_812 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_254 (ec23643_11235_1_369 e) (ec23643_11235_1_748 e d) (ec23643_11235_1_861 e d))

private theorem ec23643_11235_1_909 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_454 ec23643_11235_1_481) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_908 e d (ec23643_11235_1_388 e)

private theorem ec23643_11235_1_910 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 99)) ec23643_11235_1_603) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_603 Bool.false (nat_lit 99) (ec23643_11235_1_909 e d)

private theorem ec23643_11235_1_911 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_605 ec23643_11235_1_580) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_605 ec23643_11235_1_580 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_602 Bool.false (nat_lit 99) (ec23643_11235_1_789 e ec23643_11235_1_308 ec23643_11235_1_330 ec23643_11235_1_472 ec23643_11235_1_460 (ec23643_11235_1_783 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)) (ec23643_11235_1_786 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)) ec23643_11235_1_316)) (ec23643_11235_1_788 e ec23643_11235_1_564 Bool.false (nat_lit 99) (ec23643_11235_1_789 e ec23643_11235_1_102 ec23643_11235_1_308 ec23643_11235_1_359 ec23643_11235_1_467 (ec23643_11235_1_792 e ec23643_11235_1_63 ec23643_11235_1_338 (nat_lit 100) (ec23643_11235_1_783 e (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 47600)) (ec23643_11235_1_866 e))) (ec23643_11235_1_786 e ec23643_11235_1_281 ec23643_11235_1_308 (ec23643_11235_1_749 e) (ec23643_11235_1_840 e)) ec23643_11235_1_426))

private theorem ec23643_11235_1_912 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_501 (ec23643_11235_1_362 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8400) ec23643_11235_1_129 (ec23643_11235_1_658 e) (Nat.add ec23643_11235_1_579 ec23643_11235_1_509) ec23643_11235_1_501 (ec23643_11235_1_362 e) (Nat.add ec23643_11235_1_282 ec23643_11235_1_263) (ec23643_11235_1_155 ec23643_11235_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_687 e) ec23643_11235_1_330 ec23643_11235_1_345 ec23643_11235_1_282 ec23643_11235_1_263 (ec23643_11235_1_686 e ec23643_11235_1_85 ec23643_11235_1_330 (ec23643_11235_1_582 e) (ec23643_11235_1_685 e)) (ec23643_11235_1_693 e ec23643_11235_1_318 ec23643_11235_1_242 (nat_lit 8) (ec23643_11235_1_686 e ec23643_11235_1_15 ec23643_11235_1_318 ec23643_11235_1_194 (ec23643_11235_1_824 e)))) (ec23643_11235_1_683 e ec23643_11235_1_39 (ec23643_11235_1_362 e) ec23643_11235_1_457 (ec23643_11235_1_780 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_897 e ec_h0)

private theorem ec23643_11235_1_913 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_600 ec23643_11235_1_389) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_600 ec23643_11235_1_389 Bool.false Bool.true (ec23643_11235_1_788 e ec23643_11235_1_588 Bool.false (nat_lit 99) (ec23643_11235_1_793 e ec23643_11235_1_330 (ec23643_11235_1_111 e) ec23643_11235_1_463 ec23643_11235_1_413 (ec23643_11235_1_783 e ec23643_11235_1_256 ec23643_11235_1_330 (ec23643_11235_1_735 e) (ec23643_11235_1_844 e)) (ec23643_11235_1_860 e) (ec23643_11235_1_523 e ec_h0))) (ec23643_11235_1_788 e ec23643_11235_1_355 Bool.true (nat_lit 9369) (ec23643_11235_1_787 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_335 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_784 e)) (ec23643_11235_1_867 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

private theorem ec23643_11235_1_914 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_339 e) ec23643_11235_1_329 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_339 e) ec23643_11235_1_329) (ec23643_11235_1_362 e) ec23643_11235_1_501 (ec23643_11235_1_43 (nat_lit 8) (ec23643_11235_1_339 e) ec23643_11235_1_314 (ec23643_11235_1_581 e ec_h0)) (ec23643_11235_1_912 e ec_h0)

private theorem ec23643_11235_1_915 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_329 (ec23643_11235_1_339 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_11235_1_339 e) ec23643_11235_1_329 (ec23643_11235_1_914 e ec_h0)

private theorem ec23643_11235_1_916 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_734 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_611 ec23643_11235_1_734) (Bool.or Bool.false Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_611 ec23643_11235_1_734 Bool.false Bool.true (ec23643_11235_1_910 e d)

private theorem ec23643_11235_1_917 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_662 ec23643_11235_1_742) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_662 ec23643_11235_1_742 Bool.true Bool.true (ec23643_11235_1_913 e ec_h0)

private theorem ec23643_11235_1_918 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_445 ec23643_11235_1_443) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_902 e ec_h0 (ec23643_11235_1_678 e ec23643_11235_1_418 Bool.true (nat_lit 63) (ec23643_11235_1_679 e ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_279 ec23643_11235_1_227 (ec23643_11235_1_676 e ec23643_11235_1_318 ec23643_11235_1_258 (nat_lit 10) (ec23643_11235_1_667 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e))) (ec23643_11235_1_675 e ec23643_11235_1_63 ec23643_11235_1_196 (nat_lit 7) (ec23643_11235_1_833 e)) ec23643_11235_1_841))

private theorem ec23643_11235_1_919 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) ec23643_11235_1_452 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_673 e ec23643_11235_1_592 ec23643_11235_1_452 Bool.true Bool.true (ec23643_11235_1_918 e ec_h0)

private theorem ec23643_11235_1_920 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_813 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_306 d) (ec23643_11235_1_401 e)) (Nat.add ec23643_11235_1_436 ec23643_11235_1_453) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_816 e d (ec23643_11235_1_306 d) (ec23643_11235_1_401 e) ec23643_11235_1_436 ec23643_11235_1_453 (ec23643_11235_1_810 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_118 (ec23643_11235_1_401 e) (ec23643_11235_1_691 e d) (ec23643_11235_1_869 e d))

private theorem ec23643_11235_1_921 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_598 ec23643_11235_1_596) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_598 ec23643_11235_1_596 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_587 Bool.false (nat_lit 99) (ec23643_11235_1_789 e (ec23643_11235_1_357 e) (ec23643_11235_1_393 e) ec23643_11235_1_450 ec23643_11235_1_439 (ec23643_11235_1_783 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)) (ec23643_11235_1_786 e ec23643_11235_1_171 (ec23643_11235_1_393 e) (ec23643_11235_1_671 e) (ec23643_11235_1_851 e)) (ec23643_11235_1_354 e))) (ec23643_11235_1_788 e ec23643_11235_1_593 Bool.false (nat_lit 99) (ec23643_11235_1_789 e (ec23643_11235_1_154 e) (ec23643_11235_1_357 e) ec23643_11235_1_440 ec23643_11235_1_455 (ec23643_11235_1_792 e (ec23643_11235_1_111 e) ec23643_11235_1_422 (nat_lit 3) (ec23643_11235_1_783 e ec23643_11235_1_146 (ec23643_11235_1_111 e) (ec23643_11235_1_619 e) (ec23643_11235_1_855 e))) (ec23643_11235_1_786 e ec23643_11235_1_245 (ec23643_11235_1_357 e) (ec23643_11235_1_708 e) (ec23643_11235_1_847 e)) (ec23643_11235_1_295 e)))

private theorem ec23643_11235_1_922 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_98 ec23643_11235_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_879 e d (ec23643_11235_1_810 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d))

private theorem ec23643_11235_1_923 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_634 ec23643_11235_1_654) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_634 ec23643_11235_1_654 Bool.false Bool.false (ec23643_11235_1_821 e d ec23643_11235_1_630 Bool.false (nat_lit 99) (ec23643_11235_1_815 e d (ec23643_11235_1_484 e) (ec23643_11235_1_464 e) ec23643_11235_1_487 ec23643_11235_1_499 (ec23643_11235_1_812 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)) (ec23643_11235_1_856 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false (ec23643_11235_1_464 e)).2)) (ec23643_11235_1_821 e d ec23643_11235_1_650 Bool.false (nat_lit 25499) (ec23643_11235_1_817 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_11235_1_339 e)) (ec23643_11235_1_464 e) ec23643_11235_1_521 ec23643_11235_1_499 (ec23643_11235_1_822 e d (ec23643_11235_1_339 e) ec23643_11235_1_514 (nat_lit 2) (ec23643_11235_1_812 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d))) (ec23643_11235_1_856 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec23643_11235_1_464 e) (ec23643_11235_1_339 e) Bool.false (nat_lit 2) (nat_lit 0) (ec23643_11235_1_461 e))))

private theorem ec23643_11235_1_924 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_669 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_919 e ec_h0 (ec23643_11235_1_673 e ec23643_11235_1_298 ec23643_11235_1_274 Bool.false Bool.true (ec23643_11235_1_678 e ec23643_11235_1_260 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_669 e) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_238 (ec23643_11235_1_674 e) (ec23643_11235_1_661 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec23643_11235_1_678 e ec23643_11235_1_233 Bool.true (nat_lit 186121791) (ec23643_11235_1_679 e OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_196 (ec23643_11235_1_674 e) (ec23643_11235_1_833 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

private theorem ec23643_11235_1_925 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_346 ec23643_11235_1_112 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_466 ec23643_11235_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_346 ec23643_11235_1_112 ec23643_11235_1_466 ec23643_11235_1_404 (ec23643_11235_1_822 e d ec23643_11235_1_318 ec23643_11235_1_462 (nat_lit 100) (ec23643_11235_1_812 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d))) (ec23643_11235_1_820 e d ec23643_11235_1_63 ec23643_11235_1_381 (nat_lit 70) (ec23643_11235_1_874 e d))

private theorem ec23643_11235_1_926 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_466 ec23643_11235_1_404) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_925 e d OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.2

private theorem ec23643_11235_1_927 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT ec23643_11235_1_101 (ec23643_11235_1_528 e d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_416 ec23643_11235_1_408) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_101 (ec23643_11235_1_528 e d) ec23643_11235_1_416 ec23643_11235_1_408 (ec23643_11235_1_812 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d))

private theorem ec23643_11235_1_928 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) ec23643_11235_1_740 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_585 ec23643_11235_1_740) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d ec23643_11235_1_585 ec23643_11235_1_740 Bool.true Bool.false (ec23643_11235_1_926 e d)

private theorem ec23643_11235_1_929 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @LT.lt Real Real.instLT (ec23643_11235_1_306 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_57 d) ec23643_11235_1_343) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_433 ec23643_11235_1_626) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_819 e d (ec23643_11235_1_306 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec23643_11235_1_57 d) ec23643_11235_1_343) ec23643_11235_1_433 ec23643_11235_1_626 (ec23643_11235_1_812 e d ec23643_11235_1_84 (ec23643_11235_1_306 d) (ec23643_11235_1_624 e d) (ec23643_11235_1_870 e d)) (ec23643_11235_1_816 e d (ec23643_11235_1_57 d) ec23643_11235_1_343 ec23643_11235_1_503 ec23643_11235_1_474 (ec23643_11235_1_810 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)) (ec23643_11235_1_820 e d ec23643_11235_1_318 ec23643_11235_1_458 (nat_lit 1) (ec23643_11235_1_810 e d ec23643_11235_1_186 ec23643_11235_1_318 (ec23643_11235_1_719 e d) (ec23643_11235_1_868 e d))))

private theorem ec23643_11235_1_930 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_539 e) ec23643_11235_1_101 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 744491600) ec23643_11235_1_148 (ec23643_11235_1_631 e) (Nat.add ec23643_11235_1_592 ec23643_11235_1_452) (ec23643_11235_1_539 e) ec23643_11235_1_101 (Nat.add ec23643_11235_1_277 ec23643_11235_1_285) (ec23643_11235_1_162 ec23643_11235_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_669 e) (ec23643_11235_1_401 e) ec23643_11235_1_342 ec23643_11235_1_277 ec23643_11235_1_285 (ec23643_11235_1_661 e ec23643_11235_1_78 (ec23643_11235_1_401 e) ec23643_11235_1_526 (ec23643_11235_1_660 e)) (ec23643_11235_1_675 e ec23643_11235_1_318 ec23643_11235_1_268 (nat_lit 64) (ec23643_11235_1_661 e ec23643_11235_1_42 ec23643_11235_1_318 ec23643_11235_1_347 (ec23643_11235_1_777 e)))) (ec23643_11235_1_667 e ec23643_11235_1_11 ec23643_11235_1_101 ec23643_11235_1_165 (ec23643_11235_1_806 e)) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_924 e ec_h0)

private theorem ec23643_11235_1_931 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_63 (ec23643_11235_1_399 e) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_63 (ec23643_11235_1_399 e)) ec23643_11235_1_101 (ec23643_11235_1_539 e) (ec23643_11235_1_56 ec23643_11235_1_63 (ec23643_11235_1_380 e) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec23643_11235_1_930 e ec_h0)

private theorem ec23643_11235_1_932 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT (ec23643_11235_1_399 e) ec23643_11235_1_63 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec23643_11235_1_63 (ec23643_11235_1_399 e) (ec23643_11235_1_931 e ec_h0)

private theorem ec23643_11235_1_933 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_533 ec23643_11235_1_717) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_533 ec23643_11235_1_717 Bool.true Bool.false (ec23643_11235_1_769 e d ec23643_11235_1_350 ec23643_11235_1_390 Bool.true Bool.false (ec23643_11235_1_768 e d ec23643_11235_1_320 Bool.true (nat_lit 1208925819614629173657597) (ec23643_11235_1_767 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_310 (ec23643_11235_1_762 e d) (ec23643_11235_1_858 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec23643_11235_1_768 e d ec23643_11235_1_364 Bool.false (nat_lit 65535) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec23643_11235_1_761 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_340 (ec23643_11235_1_762 e d) (ec23643_11235_1_760 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))) (ec23643_11235_1_905 e d)

private theorem ec23643_11235_1_934 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_427 ec23643_11235_1_456) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_899 e d (ec23643_11235_1_821 e d ec23643_11235_1_435 Bool.false (nat_lit 99) (ec23643_11235_1_817 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_101 (nat_lit 0) ec23643_11235_1_412 (ec23643_11235_1_823 e d) (ec23643_11235_1_810 e d ec23643_11235_1_37 ec23643_11235_1_101 (ec23643_11235_1_591 e d) (ec23643_11235_1_871 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.false)))

private theorem ec23643_11235_1_935 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add ec23643_11235_1_230 ec23643_11235_1_218) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_729 e d (ec23643_11235_1_399 e) ec23643_11235_1_63 ec23643_11235_1_230 ec23643_11235_1_218 (ec23643_11235_1_726 e d (ec23643_11235_1_380 e) ec23643_11235_1_182 (nat_lit 18446744073709551616) (ec23643_11235_1_724 e d (nat_lit 1) (ec23643_11235_1_380 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825856)) (ec23643_11235_1_839 e d))) (ec23643_11235_1_838 e d) (ec23643_11235_1_932 e ec_h0)

private theorem ec23643_11235_1_936 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) ec23643_11235_1_770 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_741 ec23643_11235_1_770) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d ec23643_11235_1_741 ec23643_11235_1_770 Bool.true Bool.true (ec23643_11235_1_933 e d)

private theorem ec23643_11235_1_937 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) ec23643_11235_1_620 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.add ec23643_11235_1_385 ec23643_11235_1_620) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_727 e d ec23643_11235_1_385 ec23643_11235_1_620 Bool.true Bool.true (ec23643_11235_1_935 e ec_h0 d)

private theorem ec23643_11235_1_938 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_478 ec23643_11235_1_513) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_819 e d ec23643_11235_1_329 (ec23643_11235_1_339 e) ec23643_11235_1_478 ec23643_11235_1_513 (ec23643_11235_1_822 e d ec23643_11235_1_314 ec23643_11235_1_468 (nat_lit 256) (ec23643_11235_1_812 e d ec23643_11235_1_246 ec23643_11235_1_314 (ec23643_11235_1_738 e d) (ec23643_11235_1_865 e d))) (ec23643_11235_1_810 e d ec23643_11235_1_333 (ec23643_11235_1_339 e) (ec23643_11235_1_800 e d) (ec23643_11235_1_811 e d)) (ec23643_11235_1_915 e ec_h0)

private theorem ec23643_11235_1_939 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 50999)) ec23643_11235_1_632) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_632 Bool.true (nat_lit 50999) (ec23643_11235_1_938 e ec_h0 d)

private theorem ec23643_11235_1_940 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_384 e) ec23643_11235_1_98 → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_898 e ec_h0 (ec23643_11235_1_903 e ec_h0)

private theorem ec23643_11235_1_941 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → @LT.lt Real Real.instLT ec23643_11235_1_98 (ec23643_11235_1_384 e) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_11235_1_384 e) ec23643_11235_1_98 (ec23643_11235_1_940 e ec_h0)

private theorem ec23643_11235_1_942 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (ec23643_11235_1_528 e d) (ec23643_11235_1_515 e d) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_400 ec23643_11235_1_583) Bool.false :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_815 e d (ec23643_11235_1_528 e d) (ec23643_11235_1_515 e d) ec23643_11235_1_400 ec23643_11235_1_583 (ec23643_11235_1_812 e d ec23643_11235_1_12 (ec23643_11235_1_528 e d) ec23643_11235_1_198 (ec23643_11235_1_872 e d)) (ec23643_11235_1_920 e d)

private theorem ec23643_11235_1_943 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_398 ec23643_11235_1_473) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_922 e d (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec23643_11235_1_314 ec23643_11235_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec23643_11235_1_314 ec23643_11235_1_98) ec23643_11235_1_330 ec23643_11235_1_429 (ec23643_11235_1_56 ec23643_11235_1_314 ec23643_11235_1_63 ec23643_11235_1_317) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 6640) ec23643_11235_1_123 ec23643_11235_1_622 (Nat.add ec23643_11235_1_538 ec23643_11235_1_518) ec23643_11235_1_429 ec23643_11235_1_330 (Nat.add ec23643_11235_1_244 ec23643_11235_1_284) (ec23643_11235_1_153 ec23643_11235_1_79) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP ec23643_11235_1_637 ec23643_11235_1_101 ec23643_11235_1_342 ec23643_11235_1_244 ec23643_11235_1_284 (ec23643_11235_1_639 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801) (ec23643_11235_1_643 ec23643_11235_1_318 ec23643_11235_1_255 (nat_lit 64) (ec23643_11235_1_639 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772))) (ec23643_11235_1_640 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638) (nat_lit 9) ((by decide +kernel)) (ec23643_11235_1_642 ec23643_11235_1_538 ec23643_11235_1_518 Bool.true Bool.true (ec23643_11235_1_642 ec23643_11235_1_297 ec23643_11235_1_442 Bool.false Bool.true (ec23643_11235_1_647 ec23643_11235_1_257 Bool.false (nat_lit 9) (ec23643_11235_1_645 ec23643_11235_1_101 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_236 (nat_lit 0) (ec23643_11235_1_640 ec23643_11235_1_20 ec23643_11235_1_101 ec23643_11235_1_204 ec23643_11235_1_801) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec23643_11235_1_637) ec23643_11235_1_211)) (ec23643_11235_1_647 ec23643_11235_1_421 Bool.true (nat_lit 63) (ec23643_11235_1_644 ec23643_11235_1_344 ec23643_11235_1_108 ec23643_11235_1_286 ec23643_11235_1_226 (ec23643_11235_1_646 ec23643_11235_1_318 ec23643_11235_1_262 (nat_lit 10) (ec23643_11235_1_640 ec23643_11235_1_38 ec23643_11235_1_318 ec23643_11235_1_348 ec23643_11235_1_772)) (ec23643_11235_1_643 ec23643_11235_1_63 ec23643_11235_1_197 (nat_lit 7) ec23643_11235_1_829) ec23643_11235_1_841))) (ec23643_11235_1_642 ec23643_11235_1_449 ec23643_11235_1_272 Bool.false Bool.true (ec23643_11235_1_647 ec23643_11235_1_417 Bool.false (nat_lit 9) (ec23643_11235_1_645 ec23643_11235_1_102 ec23643_11235_1_330 ec23643_11235_1_219 ec23643_11235_1_292 (ec23643_11235_1_646 ec23643_11235_1_63 ec23643_11235_1_190 (nat_lit 100) (ec23643_11235_1_640 (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6640)) ec23643_11235_1_825)) (ec23643_11235_1_639 ec23643_11235_1_79 ec23643_11235_1_330 ec23643_11235_1_524 ec23643_11235_1_638) ec23643_11235_1_732)) (ec23643_11235_1_647 ec23643_11235_1_248 Bool.true (nat_lit 551) (ec23643_11235_1_644 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec23643_11235_1_637) ec23643_11235_1_829 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))

private theorem ec23643_11235_1_944 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_578 ec23643_11235_1_709) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_578 ec23643_11235_1_709 Bool.false Bool.false (ec23643_11235_1_788 e ec23643_11235_1_560 Bool.false (nat_lit 99) (ec23643_11235_1_795 e (ec23643_11235_1_362 e) (ec23643_11235_1_159 e) ec23643_11235_1_410 ec23643_11235_1_434 (ec23643_11235_1_783 e ec23643_11235_1_87 (ec23643_11235_1_362 e) ec23643_11235_1_505 (ec23643_11235_1_859 e)) (ec23643_11235_1_790 e (ec23643_11235_1_111 e) ec23643_11235_1_413 (nat_lit 2) (ec23643_11235_1_860 e)) (ec23643_11235_1_296 e))) (ec23643_11235_1_921 e)

private theorem ec23643_11235_1_945 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ (nat_lit 13055999)) ec23643_11235_1_584) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d ec23643_11235_1_584 Bool.true (nat_lit 13055999) (ec23643_11235_1_943 e d)

private theorem ec23643_11235_1_946 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_551 ec23643_11235_1_718) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_906 e (ec23643_11235_1_911 e)

private theorem ec23643_11235_1_947 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_771 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_745 ec23643_11235_1_771) (Bool.or Bool.false Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) ↦ ec23643_11235_1_794 e ec23643_11235_1_745 ec23643_11235_1_771 Bool.false Bool.false (ec23643_11235_1_944 e)

private theorem ec23643_11235_1_948 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add ec23643_11235_1_321 ec23643_11235_1_397) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_767 e d ec23643_11235_1_98 (ec23643_11235_1_384 e) ec23643_11235_1_321 ec23643_11235_1_397 (ec23643_11235_1_764 e d ec23643_11235_1_63 ec23643_11235_1_304 (nat_lit 18446744073709551616) (ec23643_11235_1_759 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516700135440)) (ec23643_11235_1_854 e d))) (ec23643_11235_1_759 e d ec23643_11235_1_202 (ec23643_11235_1_369 e) (ec23643_11235_1_720 e d) (ec23643_11235_1_842 e d)) (ec23643_11235_1_941 e ec_h0)

private theorem ec23643_11235_1_949 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ (nat_lit 65535)) ec23643_11235_1_517) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) ↦ ec23643_11235_1_768 e d ec23643_11235_1_517 Bool.true (nat_lit 65535) (ec23643_11235_1_948 e ec_h0 d)

private theorem ec23643_11235_1_950 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add ec23643_11235_1_585 ec23643_11235_1_740) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_928 e d (ec23643_11235_1_923 e d)

private theorem ec23643_11235_1_951 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_662 ec23643_11235_1_742) (Bool.or Bool.true Bool.true) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_917 e ec_h0 (ec23643_11235_1_946 e)

private theorem ec23643_11235_1_952 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) ec23643_11235_1_809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_784 e) (Nat.add ec23643_11235_1_778 ec23643_11235_1_809) (Bool.or Bool.true Bool.false) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) ↦ ec23643_11235_1_794 e ec23643_11235_1_778 ec23643_11235_1_809 Bool.true Bool.false (ec23643_11235_1_951 e ec_h0)

private theorem ec23643_11235_1_954 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_768 e d

private theorem ec23643_11235_1_956 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_40 (ec23643_11235_1_699 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_703 e d

private theorem ec23643_11235_1_957 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_5 ec23643_11235_1_208 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_733 e d

private theorem ec23643_11235_1_958 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_724 e d

private theorem ec23643_11235_1_960 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_818 e d

private theorem ec23643_11235_1_961 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_760 e d

private theorem ec23643_11235_1_962 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_556 e d) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_556 e d) (Nat.add k l) Bool.true :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_559 e d

private theorem ec23643_11235_1_964 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_75 (ec23643_11235_1_707 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_712 e d

private theorem ec23643_11235_1_967 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_46 (ec23643_11235_1_610 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_803 e d

private theorem ec23643_11235_1_968 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_86 (ec23643_11235_1_628 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_808 e d

private theorem ec23643_11235_1_970 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_723 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_728 e d

private theorem ec23643_11235_1_971 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) ec23643_11235_1_139 (ec23643_11235_1_715 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_722 e d

private theorem ec23643_11235_1_972 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_702 e d

private theorem ec23643_11235_1_974 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec23643_11235_1_701 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_705 e d

private theorem ec23643_11235_1_975 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) ec23643_11235_1_9 (ec23643_11235_1_590 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_799 e d

private theorem ec23643_11235_1_976 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) ec23643_11235_1_51 (ec23643_11235_1_586 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_853 e d

private theorem ec23643_11235_1_978 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_761 e d) (Nat.add k l) (Bool.or s t) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_769 e d

private theorem ec23643_11235_1_980 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_557 e d

private theorem ec23643_11235_1_981 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) ec23643_11235_1_26 ec23643_11235_1_180 :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_831 e d

private theorem ec23643_11235_1_982 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) ec23643_11235_1_41 (ec23643_11235_1_541 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_555 e d

private theorem ec23643_11235_1_986 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_711 e d

private theorem ec23643_11235_1_988 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec23643_11235_1_61 (ec23643_11235_1_520 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec23643_11235_1_61 (ec23643_11235_1_520 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_552 e d

private theorem ec23643_11235_1_989 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_40 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_704 e d

private theorem ec23643_11235_1_990 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 295147905179352825856) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 295147905179352825856) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 295147905179352825856) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec23643_11235_1_139 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_721 e d

private theorem ec23643_11235_1_991 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec23643_11235_1_75 (ec23643_11235_1_707 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_75 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_714 e d

private theorem ec23643_11235_1_992 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec23643_11235_1_813 e d) (Nat.mul (Nat.succ n) k) s :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_821 e d

private theorem ec23643_11235_1_993 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516700135440) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516700135440) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516700135440) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_283 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_759 e d

private theorem ec23643_11235_1_995 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 147573952589676412924) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 147573952589676412924) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 147573952589676412924) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec23643_11235_1_41 d_1) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) ↦ ec23643_11235_1_554 e d

private theorem ec23643_11235_1_996 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT ec23643_11235_1_63 (ec23643_11235_1_985 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec23643_11235_1_985 e d) ec23643_11235_1_63 h

private theorem ec23643_11235_1_997 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT ec23643_11235_1_63 (ec23643_11235_1_973 e d) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ ec23643_11235_1_138 (ec23643_11235_1_707 e d) (Nat.add ec23643_11235_1_325 ec23643_11235_1_379) ec23643_11235_1_63 (ec23643_11235_1_973 e d) ec23643_11235_1_134 ec23643_11235_1_214 (ec23643_11235_1_986 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_981 e d)) (ec23643_11235_1_991 e d ec23643_11235_1_46 (ec23643_11235_1_973 e d) (ec23643_11235_1_953 e d) (ec23643_11235_1_964 e d)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_977 e d) ec23643_11235_1_325 ec23643_11235_1_379 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_977 e d) ec23643_11235_1_63 (ec23643_11235_1_985 e d) ec23643_11235_1_140 ec23643_11235_1_166 (ec23643_11235_1_991 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec23643_11235_1_981 e d)) (ec23643_11235_1_986 e d ec23643_11235_1_26 (ec23643_11235_1_985 e d) ec23643_11235_1_180 (ec23643_11235_1_967 e d)) (ec23643_11235_1_996 e d h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_977 e d) (ec23643_11235_1_985 e d) (ec23643_11235_1_959 e d) ec23643_11235_1_191 ec23643_11235_1_265 (ec23643_11235_1_991 e d ec23643_11235_1_26 (ec23643_11235_1_985 e d) ec23643_11235_1_180 (ec23643_11235_1_967 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_977 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) ec23643_11235_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_977 e d)) (ec23643_11235_1_986 e d ec23643_11235_1_46 (ec23643_11235_1_973 e d) (ec23643_11235_1_953 e d) (ec23643_11235_1_964 e d))) (ec23643_11235_1_988 e d)))

private theorem ec23643_11235_1_998 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) ec23643_11235_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec23643_11235_1_973 e d)) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ ec23643_11235_1_52 (nat_lit 0) ec23643_11235_1_63 (ec23643_11235_1_973 e d) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (ec23643_11235_1_997 e d h)

private theorem ec23643_11235_1_999 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat), Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec23643_11235_1_291 d) (ec23643_11235_1_380 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_291 d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec23643_11235_1_380 e))) :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (d : Nat) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_11235_1_291 d) (ec23643_11235_1_380 e)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8) ec23643_11235_1_40 (ec23643_11235_1_699 e d) (Nat.add ec23643_11235_1_144 ec23643_11235_1_305) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) (ec23643_11235_1_53 ec23643_11235_1_9) (ec23643_11235_1_974 e d) (ec23643_11235_1_989 e d ec23643_11235_1_9 (ec23643_11235_1_973 e d) (ec23643_11235_1_963 e d) (ec23643_11235_1_956 e d)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_955 e d) ec23643_11235_1_144 ec23643_11235_1_305 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec23643_11235_1_955 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_985 e d) (nat_lit 0) ec23643_11235_1_74 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_955 e d)) (ec23643_11235_1_972 e d (nat_lit 1) (ec23643_11235_1_985 e d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23643_11235_1_975 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (ec23643_11235_1_985 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec23643_11235_1_996 e d h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_955 e d) (ec23643_11235_1_985 e d) (ec23643_11235_1_959 e d) ec23643_11235_1_68 ec23643_11235_1_203 (ec23643_11235_1_989 e d (nat_lit 1) (ec23643_11235_1_985 e d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8)) (ec23643_11235_1_975 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_955 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_973 e d) (nat_lit 0) ec23643_11235_1_128 (ec23643_11235_1_974 e d) (ec23643_11235_1_972 e d ec23643_11235_1_9 (ec23643_11235_1_973 e d) (ec23643_11235_1_963 e d) (ec23643_11235_1_956 e d))) (ec23643_11235_1_988 e d))))

private theorem ec23643_11235_1_1000 :
    ∀ (e : OAI.NumberTheory.Transcendence.Mobile.Layout), OAI.NumberTheory.Transcendence.Mobile.Layout.Big e → ∀ (d : Nat), @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast d) (OAI.NumberTheory.Transcendence.Mobile.Config.maxDepth (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e)) → Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) → False :=
  fun (e : OAI.NumberTheory.Transcendence.Mobile.Layout) (ec_h0 : OAI.NumberTheory.Transcendence.Mobile.Layout.Big e) (d : Nat) (hd : @LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast d) (OAI.NumberTheory.Transcendence.Mobile.Config.maxDepth (OAI.NumberTheory.Transcendence.Mobile.Layout.toConfig e))) (h : Not (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 47600) ec23643_11235_1_328 (ec23643_11235_1_779 e) (Nat.add ec23643_11235_1_778 ec23643_11235_1_809) (ec23643_11235_1_952 e ec_h0 (ec23643_11235_1_947 e (ec23643_11235_1_888 e (ec23643_11235_1_907 e ec_h0 (ec23643_11235_1_788 e ec23643_11235_1_681 Bool.false (nat_lit 99) (ec23643_11235_1_876 e (ec23643_11235_1_896 e ec_h0 (ec23643_11235_1_883 e d (ec23643_11235_1_960 e d ec23643_11235_1_802 ec23643_11235_1_826 Bool.true Bool.true (ec23643_11235_1_960 e d ec23643_11235_1_731 ec23643_11235_1_757 Bool.true Bool.true (ec23643_11235_1_960 e d ec23643_11235_1_636 ec23643_11235_1_589 Bool.false Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_633 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec23643_11235_1_813 e d) (ec23643_11235_1_57 d) (ec23643_11235_1_484 e) ec23643_11235_1_504 ec23643_11235_1_489 (ec23643_11235_1_812 e d ec23643_11235_1_326 (ec23643_11235_1_57 d) (ec23643_11235_1_798 e d) (ec23643_11235_1_843 e d)) (ec23643_11235_1_810 e d ec23643_11235_1_289 (ec23643_11235_1_484 e) (ec23643_11235_1_763 e d) (ec23643_11235_1_857 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false (ec23643_11235_1_29 d) (ec23643_11235_1_469 e) hd (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec23643_11235_1_29 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec23643_11235_1_29 d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec23643_11235_1_984 e d) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.false (ec23643_11235_1_380 e) (ec23643_11235_1_29 d)).2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_380 e) (ec23643_11235_1_382 e).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 147573952589676412924) ec23643_11235_1_41 (ec23643_11235_1_541 e d) (Nat.add ec23643_11235_1_319 ec23643_11235_1_210) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec23643_11235_1_984 e d) (nat_lit 0) (ec23643_11235_1_65 ec23643_11235_1_5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec23643_11235_1_969 e d)) (ec23643_11235_1_995 e d ec23643_11235_1_5 (ec23643_11235_1_984 e d) ec23643_11235_1_208 (ec23643_11235_1_982 e d)) (nat_lit 18446744073709551615) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec23643_11235_1_969 e d) ec23643_11235_1_319 ec23643_11235_1_210 Bool.true Bool.true (ec23643_11235_1_962 e d ec23643_11235_1_110 (ec23643_11235_1_987 e d) ec23643_11235_1_133 ec23643_11235_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec23643_11235_1_969 e d) ec23643_11235_1_63 ec23643_11235_1_69 (nat_lit 18446744073709551615) (ec23643_11235_1_995 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec23643_11235_1_957 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_969 e d) (ec23643_11235_1_984 e d) ec23643_11235_1_145 (nat_lit 18446744073709551616) (ec23643_11235_1_980 e d ec23643_11235_1_5 (ec23643_11235_1_984 e d) ec23643_11235_1_208 (ec23643_11235_1_982 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 295147905179352825856) ec23643_11235_1_139 (ec23643_11235_1_715 e d) (Nat.add ec23643_11235_1_385 ec23643_11235_1_620) ec23643_11235_1_110 (ec23643_11235_1_987 e d) (Nat.mul (nat_lit 18446744073709551615) ec23643_11235_1_218) (Nat.mul (nat_lit 18446744073709551616) ec23643_11235_1_261) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec23643_11235_1_965 e d) ec23643_11235_1_63 ec23643_11235_1_218 (nat_lit 18446744073709551615) (ec23643_11235_1_838 e d)) (ec23643_11235_1_726 e d (ec23643_11235_1_984 e d) ec23643_11235_1_261 (nat_lit 18446744073709551616) (ec23643_11235_1_958 e d ec23643_11235_1_31 (ec23643_11235_1_984 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_968 e d))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_937 e ec_h0 d (ec23643_11235_1_727 e d ec23643_11235_1_444 ec23643_11235_1_506 Bool.true Bool.false (ec23643_11235_1_970 e d ec23643_11235_1_419 Bool.true (nat_lit 18446744073709551615) (ec23643_11235_1_729 e d ec23643_11235_1_63 (ec23643_11235_1_973 e d) ec23643_11235_1_241 ec23643_11235_1_278 (ec23643_11235_1_958 e d ec23643_11235_1_1 ec23643_11235_1_63 (ec23643_11235_1_430 e) (ec23643_11235_1_834 e d)) (ec23643_11235_1_990 e d ec23643_11235_1_86 (ec23643_11235_1_973 e d) (ec23643_11235_1_979 e d) (ec23643_11235_1_971 e d)) (ec23643_11235_1_997 e d h))) (ec23643_11235_1_970 e d ec23643_11235_1_496 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec23643_11235_1_965 e d) (ec23643_11235_1_973 e d) (ec23643_11235_1_994 e d) ec23643_11235_1_294 ec23643_11235_1_387 (ec23643_11235_1_958 e d ec23643_11235_1_86 (ec23643_11235_1_973 e d) (ec23643_11235_1_979 e d) (ec23643_11235_1_971 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec23643_11235_1_965 e d) (ec23643_11235_1_984 e d) (ec23643_11235_1_380 e) ec23643_11235_1_267 ec23643_11235_1_200 (ec23643_11235_1_990 e d ec23643_11235_1_31 (ec23643_11235_1_984 e d) (ec23643_11235_1_488 e) (ec23643_11235_1_968 e d)) (ec23643_11235_1_990 e d (nat_lit 1) (ec23643_11235_1_380 e) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 295147905179352825856)) (ec23643_11235_1_839 e d))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec23643_11235_1_380 e) (ec23643_11235_1_291 d) (ec23643_11235_1_184 d) (ec23643_11235_1_973 e d) (ec23643_11235_1_994 e d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec23643_11235_1_447 e (ec23643_11235_1_291 d)) (ec23643_11235_1_973 e d) (ec23643_11235_1_966 e d) (ec23643_11235_1_395 e (ec23643_11235_1_291 d) (ec23643_11235_1_475 e) (ec23643_11235_1_411 d) (ec23643_11235_1_966 e d) (ec23643_11235_1_391 e) (ec23643_11235_1_302 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec23643_11235_1_291 d) (ec23643_11235_1_475 e) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_482 e))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec23643_11235_1_291 d) (ec23643_11235_1_380 e) (ec23643_11235_1_411 d) (ec23643_11235_1_475 e) (ec23643_11235_1_966 e d) (ec23643_11235_1_302 d) (ec23643_11235_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec23643_11235_1_291 d) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_475 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec23643_11235_1_475 e))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec23643_11235_1_380 e) (ec23643_11235_1_29 d) ec23643_11235_1_63 (ec23643_11235_1_984 e d) (ec23643_11235_1_380 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec23643_11235_1_984 e d)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec23643_11235_1_475 e) (ec23643_11235_1_380 e) (ec23643_11235_1_475 e) (ec23643_11235_1_395 e ec23643_11235_1_63 (ec23643_11235_1_475 e) ec23643_11235_1_63 (ec23643_11235_1_475 e) (ec23643_11235_1_391 e) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' ec23643_11235_1_63) (ec23643_11235_1_482 e)) (ec23643_11235_1_391 e))) (ec23643_11235_1_205 d)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec23643_11235_1_969 e d) ec23643_11235_1_117 Bool.true (nat_lit 18446744073709551614) (ec23643_11235_1_962 e d OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec23643_11235_1_63 (nat_lit 0) ec23643_11235_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec23643_11235_1_969 e d)) (ec23643_11235_1_980 e d (nat_lit 1) ec23643_11235_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412924)) (ec23643_11235_1_957 e d)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec23643_11235_1_934 e d)) (ec23643_11235_1_950 e d)) (ec23643_11235_1_960 e d ec23643_11235_1_753 ec23643_11235_1_774 Bool.true Bool.true (ec23643_11235_1_916 e d (ec23643_11235_1_960 e d ec23643_11235_1_677 ec23643_11235_1_599 Bool.false Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_651 Bool.false (nat_lit 99) (ec23643_11235_1_942 e d (ec23643_11235_1_999 e d h))) (ec23643_11235_1_945 e d))) (ec23643_11235_1_960 e d ec23643_11235_1_562 ec23643_11235_1_747 Bool.true Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_558 Bool.true (nat_lit 99) (ec23643_11235_1_927 e d (ec23643_11235_1_998 e d h))) (ec23643_11235_1_960 e d ec23643_11235_1_698 ec23643_11235_1_635 Bool.true Bool.true (ec23643_11235_1_992 e d ec23643_11235_1_696 Bool.true (nat_lit 99) (ec23643_11235_1_929 e d (ec23643_11235_1_52 (nat_lit 1) (ec23643_11235_1_291 d) (ec23643_11235_1_29 d) (ec23643_11235_1_848 d) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4835703278458516700135440) ec23643_11235_1_283 (ec23643_11235_1_752 e d) (Nat.add ec23643_11235_1_741 ec23643_11235_1_770) (ec23643_11235_1_291 d) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec23643_11235_1_29 d)) ec23643_11235_1_437 (Nat.mul (nat_lit 2) ec23643_11235_1_425) (ec23643_11235_1_837 e d) (ec23643_11235_1_764 e d (ec23643_11235_1_29 d) ec23643_11235_1_425 (nat_lit 2) (ec23643_11235_1_993 e d ec23643_11235_1_223 (ec23643_11235_1_29 d) (ec23643_11235_1_739 e d) (ec23643_11235_1_836 e d))) (nat_lit 0) ((by decide +kernel)) (ec23643_11235_1_936 e d (ec23643_11235_1_978 e d ec23643_11235_1_730 ec23643_11235_1_680 Bool.true Bool.true (ec23643_11235_1_978 e d ec23643_11235_1_604 ec23643_11235_1_621 Bool.false Bool.true (ec23643_11235_1_954 e d ec23643_11235_1_601 Bool.false (nat_lit 65535) (ec23643_11235_1_765 e d (ec23643_11235_1_983 e d) (ec23643_11235_1_515 e d) ec23643_11235_1_322 ec23643_11235_1_535 (ec23643_11235_1_993 e d ec23643_11235_1_6 (ec23643_11235_1_983 e d) ec23643_11235_1_169 (ec23643_11235_1_976 e d)) (ec23643_11235_1_766 e d (ec23643_11235_1_306 d) (ec23643_11235_1_401 e) ec23643_11235_1_353 ec23643_11235_1_375 (ec23643_11235_1_961 e d ec23643_11235_1_66 (ec23643_11235_1_306 d) (ec23643_11235_1_623 e d) (ec23643_11235_1_846 e d)) (ec23643_11235_1_961 e d ec23643_11235_1_114 (ec23643_11235_1_401 e) (ec23643_11235_1_688 e d) (ec23643_11235_1_845 e d))) (ec23643_11235_1_999 e d h))) (ec23643_11235_1_885 e d)) (ec23643_11235_1_978 e d ec23643_11235_1_507 ec23643_11235_1_542 Bool.true Bool.true (ec23643_11235_1_954 e d ec23643_11235_1_497 Bool.true (nat_lit 65535) (ec23643_11235_1_767 e d ec23643_11235_1_101 (ec23643_11235_1_983 e d) ec23643_11235_1_341 ec23643_11235_1_327 (ec23643_11235_1_993 e d ec23643_11235_1_51 ec23643_11235_1_101 (ec23643_11235_1_586 e d) (ec23643_11235_1_850 e d)) (ec23643_11235_1_961 e d ec23643_11235_1_6 (ec23643_11235_1_983 e d) ec23643_11235_1_169 (ec23643_11235_1_976 e d)) (ec23643_11235_1_998 e d h))) (ec23643_11235_1_949 e ec_h0 d)))))))) (ec23643_11235_1_939 e ec_h0 d))))))))))))) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
private lemma obstruction [Compiler.Principle]
    (hv : ∀ G : Strategy e.setup, w.Valid → Victory G w z)
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) :
    ¬ Collapse w z d := by
  intro h
  obtain ⟨G⟩ := Compiler.Principle.strategy _ e.setup_valid
  have hc : 4*e.chip + (d+1)*(4*e.chip) ≤ e.setup.budget :=
    le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd) e.chip_nonneg]) e.chips_fit
  have ht : 0 + (d+1)*e.tick ≤ 1 := by
    exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec23643_11235_1_563 e d) ec23643_11235_1_63) (ec23643_11235_1_1000 e ec_h0 d hd)))
  obtain ⟨hw,hlose⟩ := lost_on_collapse G h le_rfl ht hc
  obtain ⟨u,y,ctl,hwin⟩ := hv G hw
  exact hwin (hlose refHom u y ctl)

lemma no_collapse [Compiler.Principle]
    (hw : w.Good) (hz : z.Good (w.P false))
    {d : ℕ} (hd : (d : ℝ) ≤ e.maxDepth) : ¬ Collapse w z d :=
  obstruction (fun G h => victory G h hw hz) hd

end OAI.NumberTheory.Transcendence.Mobile.Layout

namespace OAI.NumberTheory.Transcendence.Mobile

theorem MobilePrinciple.assemblyStep [Compiler.Principle] : MobilePrinciple := by
  refine ⟨⌈Real.exp 100⌉₊, ?_⟩
  intro B _ _ c hs hc J _ _ _ hj w z hw hz d hd
  let e : Layout := ⟨c,B,J,hc,hj⟩
  have : e.Big := ⟨Nat.ceil_le.mp hs⟩
  exact Layout.no_collapse (e := e) hw hz hd

end OAI.NumberTheory.Transcendence.Mobile
end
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

theorem OAI.NumberTheory.Transcendence.Compiler.Principle.assembled :
    OAI.NumberTheory.Transcendence.Compiler.Principle :=
  @OAI.NumberTheory.Transcendence.Compiler.Principle.assemblyStep
    (@OAI.NumberTheory.Transcendence.Tensor.Sensor.SensorPrinciple.assembled)

theorem OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled_oai :
    OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple :=
  @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assemblyStep
    (@OAI.NumberTheory.Transcendence.Compiler.Principle.assembled)
end
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled_oai := @OAI.NumberTheory.Transcendence.Mobile.MobilePrinciple.assembled_oai
