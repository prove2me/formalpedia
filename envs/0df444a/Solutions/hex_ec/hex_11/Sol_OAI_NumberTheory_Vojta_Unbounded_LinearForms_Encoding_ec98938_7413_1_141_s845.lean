-- Prove2me | solution 1 for OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T07:02:50.818411+00:00
-- url     : https://prove2.me/submissions/5d0c836d-b176-485c-bc0d-f38860332130

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.SInteger
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Valued.LocallyCompact
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_01.hex_8b.Def_OAIQ845VU014
import Theorems.hex_49.hex_33.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_s845
import Theorems.hex_55.hex_93.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s845
import Theorems.hex_4a.hex_b1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s845
import Theorems.hex_b9.hex_88.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s845
import Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
import Theorems.hex_2f.hex_df.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_s845
import Theorems.hex_96.hex_8a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s845
import Theorems.hex_b5.hex_08.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s845
import Theorems.hex_9f.hex_a4.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s845
import Theorems.hex_67.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_s845
import Theorems.hex_54.hex_fd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_s845
import Theorems.hex_15.hex_98.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_s845
import Theorems.hex_db.hex_76.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_s845
import Theorems.hex_02.hex_4a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_s845
import Theorems.hex_c7.hex_a1.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_s845
import Theorems.hex_22.hex_ed.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_s845
import Theorems.hex_a5.hex_49.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_s845
import Theorems.hex_f6.hex_4f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_s845
import Theorems.hex_7f.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_s845
import Theorems.hex_06.hex_cd.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_s845
import Theorems.hex_ad.hex_40.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_s845
import Theorems.hex_39.hex_0e.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_7413_1_115_s845
import Theorems.hex_57.hex_18.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_7413_1_116_s845
import Theorems.hex_d5.hex_6f.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_7413_1_121_s845
import Theorems.hex_0c.hex_32.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_7413_1_123_s845
import Theorems.hex_ae.hex_4b.Thm_OAI_NumberTheory_Vojta_Unbounded_LinearForms_Encoding_ec98938_7413_1_128_s845

section
-- module Solutions.OAIQ845VU.Vojta_Unbounded_LinearForms_Encoding_Denominators
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Removing the denominator

Given the quotient of integer polynomials, introduce a new variable to obtain a genuine
integer polynomial, still having the correct jet. Explicit cost bound.
-/

noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding

open MvPolynomial OAI.NumberTheory.Transcendence.PolyAction
open NumberField Real
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s : ℕ}

/-! ## Functoriality (base change and adding variables) -/

/-! ## Finite geometric series -/

variable {κ : Type*}

variable {M : ℕ}

variable {R J : ℝ}

private theorem ec98938_5534_1_363 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 d) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_364 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_5534_1_169 d) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_365 :
    ∀ (s : Nat) (R J : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 117242624) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 117242624) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 117242624) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) d t :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_367 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)

private theorem ec98938_5534_1_374 :
    ∀ (s : Nat) (R J x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_376 :
    ∀ (s : Nat) (R J x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (s : Nat) (R J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_5534_1_366 s R J)

private theorem ec98938_5534_1_381 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_163 (ec98938_5534_1_360 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J)

private theorem ec98938_5534_1_382 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_154 (ec98938_5534_1_359 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_154 (ec98938_5534_1_151 s R) (ec98938_5534_1_359 s R J) (ec98938_5534_1_381 s R J)

private theorem ec98938_5534_1_383 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_150 (ec98938_5534_1_357 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_150 (ec98938_5534_1_116 R) (ec98938_5534_1_357 s R J) (ec98938_5534_1_382 s R J)

private theorem ec98938_5534_1_385 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_146 (ec98938_5534_1_356 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_146 (ec98938_5534_1_6 R) (ec98938_5534_1_356 s R J) (ec98938_5534_1_383 s R J)

private theorem ec98938_5534_1_390 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_141 (ec98938_5534_1_355 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_141 (ec98938_5534_1_126 s) (ec98938_5534_1_355 s R J) (ec98938_5534_1_385 s R J)

private theorem ec98938_5534_1_393 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_138 (ec98938_5534_1_354 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_138 (ec98938_5534_1_148 s R) (ec98938_5534_1_354 s R J) (ec98938_5534_1_390 s R J)

private theorem ec98938_5534_1_396 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_128 (ec98938_5534_1_352 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_128 (ec98938_5534_1_155 s R) (ec98938_5534_1_352 s R J) (ec98938_5534_1_393 s R J)

private theorem ec98938_5534_1_403 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_125 (ec98938_5534_1_350 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_125 (ec98938_5534_1_25 s) (ec98938_5534_1_350 s R J) (ec98938_5534_1_396 s R J)

private theorem ec98938_5534_1_406 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_120 (ec98938_5534_1_348 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_120 (ec98938_5534_1_134 R J) (ec98938_5534_1_348 s R J) (ec98938_5534_1_403 s R J)

private theorem ec98938_5534_1_412 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_115 (ec98938_5534_1_345 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_115 (ec98938_5534_1_143 s R) (ec98938_5534_1_345 s R J) (ec98938_5534_1_406 s R J)

private theorem ec98938_5534_1_418 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_111 (ec98938_5534_1_343 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_111 J (ec98938_5534_1_343 s R J) (ec98938_5534_1_412 s R J)

private theorem ec98938_5534_1_427 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_106 (ec98938_5534_1_339 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_106 (ec98938_5534_1_234 s R) (ec98938_5534_1_339 s R J) (ec98938_5534_1_418 s R J)

private theorem ec98938_5534_1_433 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_104 (ec98938_5534_1_338 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_104 (ec98938_5534_1_144 R J) (ec98938_5534_1_338 s R J) (ec98938_5534_1_427 s R J)

private theorem ec98938_5534_1_438 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_102 (ec98938_5534_1_330 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_102 (ec98938_5534_1_269 s R J) (ec98938_5534_1_330 s R J) (ec98938_5534_1_433 s R J)

private theorem ec98938_5534_1_440 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_96 (ec98938_5534_1_316 s R J) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_96 (ec98938_5534_1_165 s R J) (ec98938_5534_1_316 s R J) (ec98938_5534_1_438 s R J)

private theorem ec98938_5534_1_445 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_93 (ec98938_5534_1_299 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_93 (ec98938_5534_1_176 s R J) (ec98938_5534_1_299 s R) (ec98938_5534_1_440 s R J)

private theorem ec98938_5534_1_449 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_82 (ec98938_5534_1_285 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_82 R (ec98938_5534_1_285 s R) (ec98938_5534_1_445 s R J)

private theorem ec98938_5534_1_454 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_74 (ec98938_5534_1_256 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_74 (ec98938_5534_1_145 s R) (ec98938_5534_1_256 s R) (ec98938_5534_1_449 s R J)

private theorem ec98938_5534_1_457 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_60 (ec98938_5534_1_204 s R) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_60 ec98938_5534_1_105 (ec98938_5534_1_204 s R) (ec98938_5534_1_454 s R J)

private theorem ec98938_5534_1_465 :
    ∀ (s : Nat) (R J : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J) ec98938_5534_1_33 ec98938_5534_1_135 :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_365 s R J ec98938_5534_1_33 (ec98938_5534_1_81 s R) ec98938_5534_1_135 (ec98938_5534_1_457 s R J)

private theorem ec98938_5534_1_471 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117242624) ec98938_5534_1_169 (ec98938_5534_1_362 s R J)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec98938_5534_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_5534_1_169 ec98938_5534_1_21) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_363 s R J ec98938_5534_1_21 ec98938_5534_1_15 ec98938_5534_1_110 (ec98938_5534_1_465 s R J)

private theorem ec98938_5534_1_479 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15)) (Nat.mul (nat_lit 5) ec98938_5534_1_197) :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_376 s R J ec98938_5534_1_15 ec98938_5534_1_197 (nat_lit 5) (ec98938_5534_1_471 s R J)

private theorem ec98938_5534_1_485 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_5534_1_366 s R J) ec98938_5534_1_13 ec98938_5534_1_262 → @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_374 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) ec98938_5534_1_13 ec98938_5534_1_201 ec98938_5534_1_262 (ec98938_5534_1_479 s R J)

private theorem ec98938_5534_1_503 :
    ∀ (s : Nat) (R J : Real), @Eq Real ec98938_5534_1_13 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_5534_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_485 s R J (ec98938_5534_1_364 s R J ec98938_5534_1_163 ec98938_5534_1_13 (ec98938_5534_1_360 s R J) (ec98938_5534_1_367 s R J))

private theorem ec98938_5534_1_504 :
    ∀ (s : Nat) (R J : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_5534_1_366 s R J) (Nat.add ec98938_5534_1_201 ec98938_5534_1_262) Bool.false :=
  fun (s : Nat) (R J : Real) ↦ ec98938_5534_1_503 s R J (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.false (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel)))

private theorem ec98938_7413_1_80 :
    ∀ (s : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec98938_7413_1_6 s) :=
  fun (s : Nat) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_s845 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7413_1_19 (ec98938_7413_1_6 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_s845 ec98938_7413_1_19 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_s845 ec98938_7413_1_19 ec98938_7413_1_13 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_s845 ec98938_7413_1_8))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_s845 ec98938_7413_1_8 s hs).1

private theorem ec98938_7413_1_109 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec98938_7413_1_37 d) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s845 (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)

private theorem ec98938_7413_1_110 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) d t :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s845 (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)

private theorem ec98938_7413_1_111 :
    ∀ (s : Nat) (R : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 80) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 80) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 80) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec98938_7413_1_37 d) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s845 (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)

private theorem ec98938_7413_1_112 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) ec98938_7413_1_37 (ec98938_7413_1_108 s R) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s845 (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R)

private theorem ec98938_7413_1_114 :
    ∀ (s : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7413_1_113 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_s845 (ec98938_7413_1_113 s R)

private theorem ec98938_7413_1_117 :
    ∀ (s : Nat) (R x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7413_1_113 s R) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec98938_7413_1_113 s R) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add k l) Bool.false :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845 (ec98938_7413_1_113 s R)

private theorem ec98938_7413_1_118 :
    ∀ (s : Nat) (R : Real) (k l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) k s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add k l) (Bool.or s_1 t) :=
  fun (s : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s845 (ec98938_7413_1_113 s R)

private theorem ec98938_7413_1_129 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) ec98938_7413_1_17 (ec98938_7413_1_83 R) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_110 s R ec98938_7413_1_17 ec98938_7413_1_38 (ec98938_7413_1_83 R) (ec98938_7413_1_128_s845 s R)

private theorem ec98938_7413_1_130 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) ec98938_7413_1_10 ec98938_7413_1_43 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_110 s R ec98938_7413_1_10 (ec98938_7413_1_54 R) ec98938_7413_1_43 (ec98938_7413_1_129 s R)

private theorem ec98938_7413_1_131 :
    ∀ (s : Nat) (R : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 80) ec98938_7413_1_37 (ec98938_7413_1_108 s R) ec98938_7413_1_0 ec98938_7413_1_28 :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_110 s R ec98938_7413_1_0 ec98938_7413_1_20 ec98938_7413_1_28 (ec98938_7413_1_130 s R)

private theorem ec98938_7413_1_134 :
    ∀ (s : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_81 ec98938_7413_1_90) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_118 s R ec98938_7413_1_81 ec98938_7413_1_90 Bool.false Bool.false (ec98938_7413_1_116_s845 s R ec98938_7413_1_79 Bool.false (nat_lit 3) (ec98938_7413_1_117 s R ec98938_7413_1_13 ec98938_7413_1_38 ec98938_7413_1_41 ec98938_7413_1_53 (ec98938_7413_1_111 s R (nat_lit 1) ec98938_7413_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec98938_7413_1_131 s R)) (ec98938_7413_1_109 s R ec98938_7413_1_17 ec98938_7413_1_38 (ec98938_7413_1_83 R) (ec98938_7413_1_128_s845 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_s845 ec98938_7413_1_38 ec98938_7413_1_13 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_s845))) (ec98938_7413_1_117 s R (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec98938_7413_1_7) ec98938_7413_1_5 ec98938_7413_1_73 ec98938_7413_1_69 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s845 (ec98938_7413_1_113 s R) ec98938_7413_1_7 ec98938_7413_1_72 (nat_lit 5) (ec98938_7413_1_111 s R ec98938_7413_1_36 ec98938_7413_1_7 (ec98938_7413_1_105 s R) (ec98938_7413_1_112 s R))) (ec98938_7413_1_109 s R ec98938_7413_1_32 ec98938_7413_1_5 (ec98938_7413_1_104 s R) (ec98938_7413_1_121_s845 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_s845 Bool.true (nat_lit 32) (nat_lit 5) (nat_lit 2) ((by decide +kernel))))

private theorem ec98938_7413_1_135 :
    ∀ (s : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_84 ec98938_7413_1_51) (Bool.or Bool.false Bool.true) :=
  fun (s : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ ec98938_7413_1_118 s R ec98938_7413_1_84 ec98938_7413_1_51 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_s845 (ec98938_7413_1_113 s R) ec98938_7413_1_20 (ec98938_7413_1_11 s) ec98938_7413_1_44 ec98938_7413_1_66 (ec98938_7413_1_111 s R ec98938_7413_1_0 ec98938_7413_1_20 ec98938_7413_1_28 (ec98938_7413_1_130 s R)) (ec98938_7413_1_109 s R ec98938_7413_1_31 (ec98938_7413_1_11 s) (ec98938_7413_1_103 s R) (ec98938_7413_1_123_s845 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_s845 Bool.true ec98938_7413_1_13 (ec98938_7413_1_6 s) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_s845 s).2 (ec98938_7413_1_80 s hs)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845)) (ec98938_7413_1_116_s845 s R ec98938_7413_1_45 Bool.true (nat_lit 3) (ec98938_7413_1_115_s845 s R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7413_1_13 (nat_lit 0) ec98938_7413_1_42 (ec98938_7413_1_114 s R) (ec98938_7413_1_109 s R (nat_lit 1) ec98938_7413_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 80)) (ec98938_7413_1_131 s R)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_s845))

private theorem ec98938_7413_1_136 :
    ∀ (s : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) ec98938_7413_1_99 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_92 ec98938_7413_1_99) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ ec98938_7413_1_118 s R ec98938_7413_1_92 ec98938_7413_1_99 Bool.true Bool.false (ec98938_7413_1_135 s R hs)

private theorem ec98938_7413_1_139 :
    ∀ (s : Nat) (R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_49 ec98938_7413_1_96) (Bool.or Bool.false Bool.false) :=
  fun (s : Nat) (R : Real) ↦ ec98938_7413_1_118 s R ec98938_7413_1_49 ec98938_7413_1_96 Bool.false Bool.false (ec98938_7413_1_117 s R OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec98938_7413_1_20 (nat_lit 0) ec98938_7413_1_46 (ec98938_7413_1_114 s R) (ec98938_7413_1_109 s R ec98938_7413_1_0 ec98938_7413_1_20 ec98938_7413_1_28 (ec98938_7413_1_130 s R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_s845 Bool.true)) (ec98938_7413_1_134 s R)

private theorem ec98938_7413_1_140 :
    ∀ (s : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_92 ec98938_7413_1_99) (Bool.or Bool.true Bool.false) :=
  fun (s : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ ec98938_7413_1_136 s R hs (ec98938_7413_1_139 s R)

private theorem ec98938_7413_1_141_s845_oai :
    ∀ (s : Nat) (R : Real), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) ec98938_7413_1_120 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec98938_7413_1_113 s R) (Nat.add ec98938_7413_1_106 ec98938_7413_1_120) (Bool.or Bool.true Bool.true) :=
  fun (s : Nat) (R : Real) (hs : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) s) ↦ ec98938_7413_1_118 s R ec98938_7413_1_106 ec98938_7413_1_120 Bool.true Bool.true (ec98938_7413_1_140 s R hs)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding
end
end

theorem solution : type_of% @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845_oai := @OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845_oai
