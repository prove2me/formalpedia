-- Prove2me | solution 1 for OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23128_s841
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T14:38:29.539189+00:00
-- url     : https://prove2.me/submissions/5b0c6e10-7dfa-45c0-b177-88d4c606e3f2

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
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
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Action
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.IrreducibleDef
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod
import Definitions.hex_87.hex_a7.Def_OAIQ841OZ011
import Definitions.hex_f0.hex_3e.Def_OAIQ841OZ025
import Theorems.hex_a5.hex_c6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_s841
import Theorems.hex_08.hex_8d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_s841
import Theorems.hex_59.hex_aa.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_s841
import Theorems.hex_64.hex_60.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_s841
import Theorems.hex_8f.hex_84.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_s841
import Theorems.hex_55.hex_bb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_s841
import Theorems.hex_d9.hex_4d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_s841
import Theorems.hex_4a.hex_00.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_s841
import Theorems.hex_ca.hex_d6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_s841
import Theorems.hex_66.hex_4b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_s841
import Theorems.hex_4e.hex_7b.Thm_OAI_NumberTheory_Transcendence_LoopD_Engine_ec53842_1252_1_20098_s841

noncomputable section
section
-- module Solutions.OAIQ841OZ.Transcendence_MixedTate_LoopD_Scales
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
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

namespace Engine

private theorem ec53842_1252_1_21277 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21278 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) d_1 t :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21279 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 872305872233851041640412622529441223911200) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 872305872233851041640412622529441223911200) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 872305872233851041640412622529441223911200) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec53842_1252_1_6800 d_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21280 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_s841 (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21282 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 : Nat) (s_1 : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ n) k_1) s_1 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21283 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21285 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21290 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x y : Real) (k_1 l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) x k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k_1 l) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21293 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B x : Real) (k_1 n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k_1) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21294 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (k_1 l : Nat) (s_1 t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) k_1 s_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add k_1 l) (Bool.or s_1 t) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_s841 (ec53842_1252_1_21281 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21298 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_576 ec53842_1252_1_6978 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec53842_1252_1_576) (Nat.mul n ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21283 ι ec_h0 k d s B ec53842_1252_1_576 ec53842_1252_1_6978

private theorem ec53842_1252_1_21460 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6666 (ec53842_1252_1_21268 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6666 (ec53842_1252_1_12121 s) (ec53842_1252_1_21268 ι ec_h0 k d s B) (ec53842_1252_1_21280 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21519 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6624 (ec53842_1252_1_21262 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6624 (ec53842_1252_1_19788 ι ec_h0 d) (ec53842_1252_1_21262 ι ec_h0 k d s B) (ec53842_1252_1_21460 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21563 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6502 (ec53842_1252_1_21245 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6502 (ec53842_1252_1_19834 ι ec_h0 d s) (ec53842_1252_1_21245 ι ec_h0 k d s B) (ec53842_1252_1_21519 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21600 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6365 (ec53842_1252_1_21217 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6365 (ec53842_1252_1_11878 s) (ec53842_1252_1_21217 ι ec_h0 k d s B) (ec53842_1252_1_21563 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21637 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6213 (ec53842_1252_1_21177 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6213 (ec53842_1252_1_12175 s) (ec53842_1252_1_21177 ι ec_h0 k d s B) (ec53842_1252_1_21600 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21687 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_6101 (ec53842_1252_1_21155 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_6101 (ec53842_1252_1_11923 s) (ec53842_1252_1_21155 ι ec_h0 k d s B) (ec53842_1252_1_21637 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21720 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5898 (ec53842_1252_1_21111 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5898 (ec53842_1252_1_19836 ι ec_h0 d s) (ec53842_1252_1_21111 ι ec_h0 k d s B) (ec53842_1252_1_21687 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21746 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5812 (ec53842_1252_1_21057 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5812 (ec53842_1252_1_19880 s B) (ec53842_1252_1_21057 ι ec_h0 k d s B) (ec53842_1252_1_21720 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21771 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5642 (ec53842_1252_1_20988 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5642 (ec53842_1252_1_19818 ι ec_h0 d s) (ec53842_1252_1_20988 ι ec_h0 k d s B) (ec53842_1252_1_21746 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21793 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5488 (ec53842_1252_1_20965 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5488 (ec53842_1252_1_19846 ι ec_h0 d s) (ec53842_1252_1_20965 ι ec_h0 k d s B) (ec53842_1252_1_21771 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21818 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5425 (ec53842_1252_1_20911 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5425 (ec53842_1252_1_19823 ι ec_h0 d s) (ec53842_1252_1_20911 ι ec_h0 k d s B) (ec53842_1252_1_21793 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21839 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5229 (ec53842_1252_1_20900 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5229 ec53842_1252_1_328 (ec53842_1252_1_20900 ι ec_h0 k d s B) (ec53842_1252_1_21818 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21861 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_5113 (ec53842_1252_1_20877 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_5113 (ec53842_1252_1_19754 B) (ec53842_1252_1_20877 ι ec_h0 k d s B) (ec53842_1252_1_21839 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21880 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4986 (ec53842_1252_1_20869 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4986 ec53842_1252_1_331 (ec53842_1252_1_20869 ι ec_h0 k d s B) (ec53842_1252_1_21861 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21904 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4746 (ec53842_1252_1_20834 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4746 ec53842_1252_1_327 (ec53842_1252_1_20834 ι ec_h0 k d s B) (ec53842_1252_1_21880 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21920 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4615 (ec53842_1252_1_20803 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4615 (ec53842_1252_1_12272 s) (ec53842_1252_1_20803 ι ec_h0 k d s B) (ec53842_1252_1_21904 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21934 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4452 (ec53842_1252_1_20754 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4452 (ec53842_1252_1_19811 s B) (ec53842_1252_1_20754 ι ec_h0 k d s B) (ec53842_1252_1_21920 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21944 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4182 (ec53842_1252_1_20729 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4182 ec53842_1252_1_326 (ec53842_1252_1_20729 ι ec_h0 k d s B) (ec53842_1252_1_21934 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21958 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_4059 (ec53842_1252_1_20684 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_4059 (ec53842_1252_1_19868 ι ec_h0 d s) (ec53842_1252_1_20684 ι ec_h0 k d s B) (ec53842_1252_1_21944 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21966 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3809 (ec53842_1252_1_20641 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3809 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_20641 ι ec_h0 k d s B) (ec53842_1252_1_21958 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21973 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3632 (ec53842_1252_1_20599 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3632 (ec53842_1252_1_19852 ι ec_h0 d s) (ec53842_1252_1_20599 ι ec_h0 k d s B) (ec53842_1252_1_21966 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21980 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3532 (ec53842_1252_1_20568 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3532 (ec53842_1252_1_19703 s B) (ec53842_1252_1_20568 ι ec_h0 k d s B) (ec53842_1252_1_21973 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21987 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3352 (ec53842_1252_1_20503 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3352 (ec53842_1252_1_19876 ι ec_h0 d s) (ec53842_1252_1_20503 ι ec_h0 k d s B) (ec53842_1252_1_21980 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21994 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_3058 (ec53842_1252_1_20418 ι ec_h0 k d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_3058 (ec53842_1252_1_12169 k) (ec53842_1252_1_20418 ι ec_h0 k d s B) (ec53842_1252_1_21987 ι ec_h0 k d s B)

private theorem ec53842_1252_1_21998 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2869 (ec53842_1252_1_20359 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2869 (ec53842_1252_1_11895 k) (ec53842_1252_1_20359 ι ec_h0 d s B) (ec53842_1252_1_21994 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22002 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2676 (ec53842_1252_1_20121 ι ec_h0 d s B) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2676 (ec53842_1252_1_19874 ι ec_h0 d s) (ec53842_1252_1_20121 ι ec_h0 d s B) (ec53842_1252_1_21998 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22007 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2435 (ec53842_1252_1_19806 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2435 (ec53842_1252_1_19775 s B) (ec53842_1252_1_19806 ι ec_h0 d s) (ec53842_1252_1_22002 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22009 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_2210 (ec53842_1252_1_19858 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_2210 (ec53842_1252_1_19774 ι ec_h0 d) (ec53842_1252_1_19858 ι ec_h0 d s) (ec53842_1252_1_22007 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22011 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) (ec53842_1252_1_19808 ι ec_h0 d s) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 ec53842_1252_1_1921) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22012 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1921 (ec53842_1252_1_19809 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1921 (ec53842_1252_1_19808 ι ec_h0 d s) (ec53842_1252_1_19809 ι ec_h0 d s) (ec53842_1252_1_22009 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22015 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1387 (ec53842_1252_1_19841 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1387 (ec53842_1252_1_19798 ι ec_h0 d s) (ec53842_1252_1_19841 ι ec_h0 d s) (ec53842_1252_1_22012 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22016 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_1004 (ec53842_1252_1_19838 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_1004 (ec53842_1252_1_19855 ι ec_h0 d s) (ec53842_1252_1_19838 ι ec_h0 d s) (ec53842_1252_1_22015 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22018 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_655 (ec53842_1252_1_19816 ι ec_h0 d s) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_655 ec53842_1252_1_2813 (ec53842_1252_1_19816 ι ec_h0 d s) (ec53842_1252_1_22016 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22021 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_508 ec53842_1252_1_3158 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_508 (ec53842_1252_1_19869 ι ec_h0 d s) ec53842_1252_1_3158 (ec53842_1252_1_22018 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22022 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B) ec53842_1252_1_35 ec53842_1252_1_1772 :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21278 ι ec_h0 k d s B ec53842_1252_1_35 ec53842_1252_1_984 ec53842_1252_1_1772 (ec53842_1252_1_22021 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22024 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 872305872233851041640412622529441223911200) ec53842_1252_1_6800 (ec53842_1252_1_21274 ι ec_h0 k d s B)) ec53842_1252_1_576 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec53842_1252_1_6800 (nat_lit 1)) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21277 ι ec_h0 k d s B (nat_lit 1) ec53842_1252_1_576 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 872305872233851041640412622529441223911200)) (ec53842_1252_1_22022 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22026 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53842_1252_1_576) (Nat.mul (nat_lit 1048576) ec53842_1252_1_6978) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21298 ι ec_h0 k d s B (nat_lit 1048576) (ec53842_1252_1_22024 ι ec_h0 k d s B)

private theorem ec53842_1252_1_22794 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec53842_1252_1_21281 ι ec_h0 k d s B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec53842_1252_1_19808 ι ec_h0 d s) ec53842_1252_1_965) (Nat.add ec53842_1252_1_7532 ec53842_1252_1_7060) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21290 ι ec_h0 k d s B (ec53842_1252_1_19808 ι ec_h0 d s) ec53842_1252_1_965 ec53842_1252_1_7532 ec53842_1252_1_7060 (ec53842_1252_1_22011 ι ec_h0 k d s B) (ec53842_1252_1_22026 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23112 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real), @LT.lt Real Real.instLT (ec53842_1252_1_19871 ι ec_h0 d s) (ec53842_1252_1_19878 ι ec_h0 d s) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8332 ec53842_1252_1_9564) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (k d s : Nat) (B : Real) ↦ ec53842_1252_1_21285 ι ec_h0 k d s B (ec53842_1252_1_19871 ι ec_h0 d s) (ec53842_1252_1_19878 ι ec_h0 d s) ec53842_1252_1_8332 ec53842_1252_1_9564 (ec53842_1252_1_21293 ι ec_h0 k d s B (ec53842_1252_1_19851 ι ec_h0 d s) ec53842_1252_1_8279 (nat_lit 65536) (ec53842_1252_1_21279 ι ec_h0 k d s B ec53842_1252_1_3809 (ec53842_1252_1_19851 ι ec_h0 d s) (ec53842_1252_1_20641 ι ec_h0 k d s B) (ec53842_1252_1_21958 ι ec_h0 k d s B))) (ec53842_1252_1_22794 ι ec_h0 k d s B)

private theorem ec53842_1252_1_23113 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_8332 ec53842_1252_1_9564) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) ↦ ec53842_1252_1_23112 ι ec_h0 k d s B (ec53842_1252_1_20098_s841 ι ec_h0 C c S k genericMarker d s hs)

private theorem ec53842_1252_1_23123 :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.mul (Nat.succ (nat_lit 1399)) ec53842_1252_1_10670) Bool.true :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) ↦ ec53842_1252_1_21282 ι ec_h0 k d s B ec53842_1252_1_10670 Bool.true (nat_lit 1399) (ec53842_1252_1_23113 ι ec_h0 C c S k genericMarker d s hs B)

private theorem ec53842_1252_1_23128_s841_oai :
    ∀ (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k → ∀ (d s : Nat), ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s → ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) ec53842_1252_1_11267 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec53842_1252_1_21281 ι ec_h0 k d s B) (Nat.add ec53842_1252_1_10688 ec53842_1252_1_11267) (Bool.or Bool.true Bool.true) :=
  fun (ι : Type) (ec_h0 : Fintype ι) (C c S k : Nat) (genericMarker : @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec53842_1252_1_278 (ec53842_1252_1_11686 ι ec_h0 C c S) k) (d s : Nat) (hs : ec53842_1252_1_46 (ec53842_1252_1_1814 (ec53842_1252_1_825 d ec53842_1252_1_513) k) s) (B : Real) ↦ ec53842_1252_1_21294 ι ec_h0 k d s B ec53842_1252_1_10688 ec53842_1252_1_11267 Bool.true Bool.true (ec53842_1252_1_23123 ι ec_h0 C c S k genericMarker d s hs B)

end Engine

end OAI.NumberTheory.Transcendence.LoopD
end

theorem solution : type_of% @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23128_s841_oai := @OAI.NumberTheory.Transcendence.LoopD.Engine.ec53842_1252_1_23128_s841_oai
