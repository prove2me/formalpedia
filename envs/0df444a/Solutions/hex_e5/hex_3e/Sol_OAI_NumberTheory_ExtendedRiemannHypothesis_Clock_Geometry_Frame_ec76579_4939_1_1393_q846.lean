-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1393_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:24:03.580897+00:00
-- url     : https://prove2.me/submissions/3d596c3a-0e36-47fe-9d62-5936eb9fe44b

import Lean
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_7f.hex_0a.Def_OAIQ846ER019
import Definitions.hex_74.hex_16.Def_OAIQ846ER026
import Theorems.hex_75.hex_2d.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_ec76579_4939_1_157_q846
import Theorems.hex_3c.hex_ec.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Geometry_Frame_ec76579_4939_1_99_q846

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

private theorem ec76579_1706_1_187 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

namespace Frame

variable {p} (c : Frame p)

private theorem ec76579_4939_1_167 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec76579_4939_1_822 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_823 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_824 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_825 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 35760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 35760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 35760) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)

private theorem ec76579_4939_1_826 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_827 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_828 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_829 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_831 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_832 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_833 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76579_4939_1_821 p c P)

private theorem ec76579_4939_1_897 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_284 (ec76579_4939_1_811 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_284 (ec76579_4939_1_333 P) (ec76579_4939_1_811 p c P) (ec76579_4939_1_823 p c P)

private theorem ec76579_4939_1_910 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_281 (ec76579_4939_1_786 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_281 (ec76579_4939_1_355 P) (ec76579_4939_1_786 p c P) (ec76579_4939_1_897 p c P)

private theorem ec76579_4939_1_919 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_277 (ec76579_4939_1_781 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_277 (ec76579_4939_1_90 p) (ec76579_4939_1_781 p c P) (ec76579_4939_1_910 p c P)

private theorem ec76579_4939_1_925 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_271 (ec76579_4939_1_775 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_271 (ec76579_4939_1_225 p) (ec76579_4939_1_775 p c P) (ec76579_4939_1_919 p c P)

private theorem ec76579_4939_1_928 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_268 (ec76579_4939_1_757 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_268 (ec76579_4939_1_47 p c) (ec76579_4939_1_757 p c P) (ec76579_4939_1_925 p c P)

private theorem ec76579_4939_1_932 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_257 (ec76579_4939_1_752 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_257 (ec76579_4939_1_26 p) (ec76579_4939_1_752 p c P) (ec76579_4939_1_928 p c P)

private theorem ec76579_4939_1_940 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_247 (ec76579_4939_1_745 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_247 (ec76579_4939_1_102 p c) (ec76579_4939_1_745 p c P) (ec76579_4939_1_932 p c P)

private theorem ec76579_4939_1_954 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_229 (ec76579_4939_1_742 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_229 ec76579_4939_1_28 (ec76579_4939_1_742 p c P) (ec76579_4939_1_940 p c P)

private theorem ec76579_4939_1_955 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_229 ec76579_4939_1_28 (ec76579_4939_1_742 p c P) (ec76579_4939_1_940 p c P)

private theorem ec76579_4939_1_956 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) ec76579_4939_1_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_229) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_229 ec76579_4939_1_28 (ec76579_4939_1_742 p c P) (ec76579_4939_1_940 p c P)

private theorem ec76579_4939_1_959 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_4939_1_28)) (Nat.mul (nat_lit 3) ec76579_4939_1_426) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_827 p c P ec76579_4939_1_28 ec76579_4939_1_426 (nat_lit 3) (ec76579_4939_1_955 p c P)

private theorem ec76579_4939_1_960 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_4939_1_28) (Nat.mul (nat_lit 256) ec76579_4939_1_425) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_826 p c P ec76579_4939_1_28 ec76579_4939_1_425 (nat_lit 256) (ec76579_4939_1_956 p c P)

private theorem ec76579_4939_1_961 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_212 (ec76579_4939_1_737 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_212 ec76579_4939_1_23 (ec76579_4939_1_737 p c P) (ec76579_4939_1_954 p c P)

private theorem ec76579_4939_1_962 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_212 ec76579_4939_1_23 (ec76579_4939_1_737 p c P) (ec76579_4939_1_954 p c P)

private theorem ec76579_4939_1_963 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) ec76579_4939_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_212 ec76579_4939_1_23 (ec76579_4939_1_737 p c P) (ec76579_4939_1_954 p c P)

private theorem ec76579_4939_1_967 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) ec76579_4939_1_23 ec76579_4939_1_408 → @Eq Real ec76579_4939_1_23 ec76579_4939_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_433 ec76579_4939_1_408) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P ec76579_4939_1_57 ec76579_4939_1_23 ec76579_4939_1_433 ec76579_4939_1_408 (ec76579_4939_1_959 p c P)

private theorem ec76579_4939_1_974 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_199 ec76579_4939_1_27 (ec76579_4939_1_734 p c P) (ec76579_4939_1_961 p c P)

private theorem ec76579_4939_1_975 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_199 (ec76579_4939_1_734 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_199 ec76579_4939_1_27 (ec76579_4939_1_734 p c P) (ec76579_4939_1_961 p c P)

private theorem ec76579_4939_1_976 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) ec76579_4939_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_199 ec76579_4939_1_27 (ec76579_4939_1_734 p c P) (ec76579_4939_1_961 p c P)

private theorem ec76579_4939_1_981 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_4939_1_27)) (Nat.mul (nat_lit 3) ec76579_4939_1_397) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_827 p c P ec76579_4939_1_27 ec76579_4939_1_397 (nat_lit 3) (ec76579_4939_1_974 p c P)

private theorem ec76579_4939_1_983 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) ec76579_4939_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_288 ec76579_4939_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_822 p c P ec76579_4939_1_192 ec76579_4939_1_25 (ec76579_4939_1_725 p c P) (ec76579_4939_1_975 p c P)

private theorem ec76579_4939_1_985 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_192 (ec76579_4939_1_725 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_192 ec76579_4939_1_25 (ec76579_4939_1_725 p c P) (ec76579_4939_1_975 p c P)

private theorem ec76579_4939_1_987 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_23) ec76579_4939_1_416 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76579_4939_1_69 ec76579_4939_1_23)) (Nat.add ec76579_4939_1_417 ec76579_4939_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_828 p c P ec76579_4939_1_69 ec76579_4939_1_23 ec76579_4939_1_417 ec76579_4939_1_416 (ec76579_4939_1_981 p c P)

private theorem ec76579_4939_1_996 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_172 (ec76579_4939_1_717 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_172 ec76579_4939_1_233 (ec76579_4939_1_717 p c P) (ec76579_4939_1_985 p c P)

private theorem ec76579_4939_1_1005 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_151 (ec76579_4939_1_686 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_151 (ec76579_4939_1_334 P) (ec76579_4939_1_686 p c P) (ec76579_4939_1_996 p c P)

private theorem ec76579_4939_1_1016 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P) ec76579_4939_1_118 (ec76579_4939_1_675 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_825 p c P ec76579_4939_1_118 (ec76579_4939_1_236 p) (ec76579_4939_1_675 p c P) (ec76579_4939_1_1005 p c P)

private theorem ec76579_4939_1_1020 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 35760) ec76579_4939_1_288 (ec76579_4939_1_818 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_288 ec76579_4939_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_824 p c P ec76579_4939_1_82 ec76579_4939_1_232 (ec76579_4939_1_644 p c P) (ec76579_4939_1_1016 p c P)

private theorem ec76579_4939_1_1027 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76579_4939_1_232)) (Nat.mul (nat_lit 594) ec76579_4939_1_343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_827 p c P ec76579_4939_1_232 ec76579_4939_1_343 (nat_lit 594) (ec76579_4939_1_1020 p c P)

private theorem ec76579_4939_1_1029 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) ec76579_4939_1_27 ec76579_4939_1_403 → @Eq Real ec76579_4939_1_27 ec76579_4939_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_343 ec76579_4939_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P ec76579_4939_1_232 ec76579_4939_1_27 ec76579_4939_1_343 ec76579_4939_1_403 (ec76579_4939_1_1020 p c P)

private theorem ec76579_4939_1_1039 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) ec76579_4939_1_73 ec76579_4939_1_432 → @LE.le Real Real.instLE ec76579_4939_1_248 ec76579_4939_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_348 ec76579_4939_1_432) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_832 p c P ec76579_4939_1_248 ec76579_4939_1_73 ec76579_4939_1_348 ec76579_4939_1_432 (ec76579_4939_1_1027 p c P)

private theorem ec76579_4939_1_1069 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_23 ec76579_4939_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_433 ec76579_4939_1_408) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_967 p c P (ec76579_4939_1_963 p c P)

private theorem ec76579_4939_1_1070 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_433 ec76579_4939_1_408) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1069 p c P ec76579_4939_1_99_q846

private theorem ec76579_4939_1_1077 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_569) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_569 Bool.false (nat_lit 255) (ec76579_4939_1_1070 p c P)

private theorem ec76579_4939_1_1082 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_549 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_579 ec76579_4939_1_549) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_579 ec76579_4939_1_549 Bool.false Bool.false (ec76579_4939_1_1077 p c P)

private theorem ec76579_4939_1_1087 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76579_4939_1_69 ec76579_4939_1_23)) (Nat.add ec76579_4939_1_417 ec76579_4939_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_987 p c P (ec76579_4939_1_962 p c P)

private theorem ec76579_4939_1_1093 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_821 p c P) ec76579_4939_1_25 ec76579_4939_1_386 → @Eq Real ec76579_4939_1_25 ec76579_4939_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_556 ec76579_4939_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_831 p c P ec76579_4939_1_139 ec76579_4939_1_25 ec76579_4939_1_556 ec76579_4939_1_386 (ec76579_4939_1_1087 p c P)

private theorem ec76579_4939_1_1114 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec76579_4939_1_248 ec76579_4939_1_73 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_348 ec76579_4939_1_432) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1039 p c P (ec76579_4939_1_960 p c P)

private theorem ec76579_4939_1_1115 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_348 ec76579_4939_1_432) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1114 p c P ec76579_4939_1_167

private theorem ec76579_4939_1_1121 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_27 ec76579_4939_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_343 ec76579_4939_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1029 p c P (ec76579_4939_1_976 p c P)

private theorem ec76579_4939_1_1122 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_343 ec76579_4939_1_403) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1121 p c P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec76579_4939_1_1123 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 2)) ec76579_4939_1_546) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_546 Bool.false (nat_lit 2) (ec76579_4939_1_1115 p c P)

private theorem ec76579_4939_1_1125 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 767)) ec76579_4939_1_525) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_525 Bool.false (nat_lit 767) (ec76579_4939_1_1122 p c P)

private theorem ec76579_4939_1_1173 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_25 ec76579_4939_1_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_556 ec76579_4939_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1093 p c P (ec76579_4939_1_983 p c P)

private theorem ec76579_4939_1_1174 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_556 ec76579_4939_1_386) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1173 p c P ec76579_4939_1_157_q846

private theorem ec76579_4939_1_1182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_661) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_833 p c P ec76579_4939_1_661 Bool.false (nat_lit 255) (ec76579_4939_1_1174 p c P)

private theorem ec76579_4939_1_1185 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_664 ec76579_4939_1_529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_664 ec76579_4939_1_529 Bool.false Bool.false (ec76579_4939_1_1182 p c P)

private theorem ec76579_4939_1_1206 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_579 ec76579_4939_1_549) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1082 p c P (ec76579_4939_1_1123 p c P)

private theorem ec76579_4939_1_1232 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_664 ec76579_4939_1_529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1185 p c P (ec76579_4939_1_1125 p c P)

private theorem ec76579_4939_1_1234 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_704 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_721 ec76579_4939_1_704) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_721 ec76579_4939_1_704 Bool.false Bool.false (ec76579_4939_1_1232 p c P)

private theorem ec76579_4939_1_1258 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_721 ec76579_4939_1_704) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1234 p c P (ec76579_4939_1_1206 p c P)

private theorem ec76579_4939_1_1259 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_815 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_778 ec76579_4939_1_815) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_829 p c P ec76579_4939_1_778 ec76579_4939_1_815 Bool.false Bool.false (ec76579_4939_1_1258 p c P)

private theorem ec76579_4939_1_1393_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) ec76579_4939_1_815 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_821 p c P) (Nat.add ec76579_4939_1_778 ec76579_4939_1_815) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1259 p c P

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1393_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1393_q846_oai
