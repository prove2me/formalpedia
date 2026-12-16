-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1269_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T15:56:23.306482+00:00
-- url     : https://prove2.me/submissions/eea24520-ee0e-43f6-b667-79cc2c0408df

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
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035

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

namespace Frame

variable {p} (c : Frame p)

private theorem ec76579_4939_1_30 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (And (@LT.lt Real Real.instLT (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (@LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

private theorem ec76579_4939_1_31 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_30 p).1

private theorem ec76579_4939_1_42 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_22 p c)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_22 p c) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (And (@LT.lt Real Real.instLT (ec76579_4939_1_22 p c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_22 p c) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (@LE.le Real Real.instLE (ec76579_4939_1_22 p c) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76579_4939_1_22 p c)

private theorem ec76579_4939_1_53 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec76579_4939_1_22 p c))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_22 p c))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) ↦ (ec76579_4939_1_42 p c).1

private theorem ec76579_4939_1_161 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37 ((by decide +kernel))

private theorem ec76579_4939_1_166 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) → @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_161 p).2

private theorem ec76579_4939_1_182 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p) ec76579_4939_1_37)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec76579_4939_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ (ec76579_4939_1_166 p).2.1

private theorem ec76579_4939_1_259 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76579_4939_1_223) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76579_4939_1_223 Bool.false (nat_lit 1000) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 1000))

private theorem ec76579_4939_1_337 :
    ∀ (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P))) (And (@LE.le Real Real.instLE (ec76579_4939_1_325 P) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P))) (And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_325 P)) (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_325 P) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P)) (ec76579_4939_1_325 P)) (And (@LE.le Real Real.instLE (ec76579_4939_1_325 P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_325 P))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_325 P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_325 P))))))) :=
  fun (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec76579_4939_1_325 P)

private theorem ec76579_4939_1_566 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec76579_4939_1_554 p c P) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_554 p c P)) (ec76579_4939_1_554 p c P)) (And (@LE.le Real Real.instLE (ec76579_4939_1_554 p c P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_554 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_554 p c P))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_554 p c P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_554 p c P)))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules Bool.true (ec76579_4939_1_554 p c P)).2.2.2

private theorem ec76579_4939_1_568 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), And (@LE.le Real Real.instLE (ec76579_4939_1_554 p c P) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_554 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_554 p c P))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@abs Real Real.lattice Real.instAddGroup (ec76579_4939_1_554 p c P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76579_4939_1_554 p c P))) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ (ec76579_4939_1_566 p c P).2

private theorem ec76579_4939_1_865 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_866 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) d t :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_867 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 47024) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 47024) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 47024) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 d) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_868 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)

private theorem ec76579_4939_1_870 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_871 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_872 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_876 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_878 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76579_4939_1_864 p c P)

private theorem ec76579_4939_1_912 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_342 (ec76579_4939_1_855 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_342 (ec76579_4939_1_335 P) (ec76579_4939_1_855 p c P) (ec76579_4939_1_868 p c P)

private theorem ec76579_4939_1_924 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_329 (ec76579_4939_1_850 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_329 (ec76579_4939_1_399 p c P) (ec76579_4939_1_850 p c P) (ec76579_4939_1_912 p c P)

private theorem ec76579_4939_1_931 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_316 (ec76579_4939_1_844 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_316 (ec76579_4939_1_353 P) (ec76579_4939_1_844 p c P) (ec76579_4939_1_924 p c P)

private theorem ec76579_4939_1_950 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (ec76579_4939_1_90 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_306) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_306 (ec76579_4939_1_90 p) (ec76579_4939_1_842 p c P) (ec76579_4939_1_931 p c P)

private theorem ec76579_4939_1_951 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_306 (ec76579_4939_1_842 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_306 (ec76579_4939_1_90 p) (ec76579_4939_1_842 p c P) (ec76579_4939_1_931 p c P)

private theorem ec76579_4939_1_968 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_290 (ec76579_4939_1_837 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_290 (ec76579_4939_1_47 p c) (ec76579_4939_1_837 p c P) (ec76579_4939_1_951 p c P)

private theorem ec76579_4939_1_969 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_47 p c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_290) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_290 (ec76579_4939_1_47 p c) (ec76579_4939_1_837 p c P) (ec76579_4939_1_951 p c P)

private theorem ec76579_4939_1_979 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_353 P) (ec76579_4939_1_335 P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_516 ec76579_4939_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P (ec76579_4939_1_335 P) (ec76579_4939_1_353 P) ec76579_4939_1_516 ec76579_4939_1_508 (ec76579_4939_1_867 p c P ec76579_4939_1_342 (ec76579_4939_1_335 P) (ec76579_4939_1_855 p c P) (ec76579_4939_1_868 p c P)) (ec76579_4939_1_865 p c P ec76579_4939_1_316 (ec76579_4939_1_353 P) (ec76579_4939_1_844 p c P) (ec76579_4939_1_924 p c P))

private theorem ec76579_4939_1_980 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_516 ec76579_4939_1_508) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_979 p c P (ec76579_4939_1_337 P).2.2.2.2.2

private theorem ec76579_4939_1_990 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_287 (ec76579_4939_1_836 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_287 (ec76579_4939_1_225 p) (ec76579_4939_1_836 p c P) (ec76579_4939_1_968 p c P)

private theorem ec76579_4939_1_999 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_679) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_679 Bool.false (nat_lit 255) (ec76579_4939_1_980 p c P)

private theorem ec76579_4939_1_1010 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_731 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_680 ec76579_4939_1_731) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_680 ec76579_4939_1_731 Bool.false Bool.false (ec76579_4939_1_999 p c P)

private theorem ec76579_4939_1_1011 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_280 (ec76579_4939_1_835 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_280 (ec76579_4939_1_60 p c) (ec76579_4939_1_835 p c P) (ec76579_4939_1_990 p c P)

private theorem ec76579_4939_1_1034 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_278 (ec76579_4939_1_820 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_278 (ec76579_4939_1_134 p c) (ec76579_4939_1_820 p c P) (ec76579_4939_1_1011 p c P)

private theorem ec76579_4939_1_1054 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (ec76579_4939_1_26 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_270 (ec76579_4939_1_26 p) (ec76579_4939_1_816 p c P) (ec76579_4939_1_1034 p c P)

private theorem ec76579_4939_1_1055 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_270 (ec76579_4939_1_816 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_270 (ec76579_4939_1_26 p) (ec76579_4939_1_816 p c P) (ec76579_4939_1_1034 p c P)

private theorem ec76579_4939_1_1056 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_26 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_270) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_270 (ec76579_4939_1_26 p) (ec76579_4939_1_816 p c P) (ec76579_4939_1_1034 p c P)

private theorem ec76579_4939_1_1061 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_26 p))) ec76579_4939_1_491 :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76579_4939_1_864 p c P) (ec76579_4939_1_26 p) ec76579_4939_1_491 (ec76579_4939_1_1054 p c P)

private theorem ec76579_4939_1_1062 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec76579_4939_1_26 p))) (Nat.mul (nat_lit 3) ec76579_4939_1_490) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_871 p c P (ec76579_4939_1_26 p) ec76579_4939_1_490 (nat_lit 3) (ec76579_4939_1_1056 p c P)

private theorem ec76579_4939_1_1065 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_267 (ec76579_4939_1_785 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_267 (ec76579_4939_1_577 p c P) (ec76579_4939_1_785 p c P) (ec76579_4939_1_1055 p c P)

private theorem ec76579_4939_1_1066 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_577 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_267 (ec76579_4939_1_577 p c P) (ec76579_4939_1_785 p c P) (ec76579_4939_1_1055 p c P)

private theorem ec76579_4939_1_1067 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (ec76579_4939_1_236 p) ec76579_4939_1_409 → @Eq Real (ec76579_4939_1_236 p) (ec76579_4939_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_494 ec76579_4939_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P (ec76579_4939_1_65 p) (ec76579_4939_1_236 p) ec76579_4939_1_494 ec76579_4939_1_409 (ec76579_4939_1_1062 p c P)

private theorem ec76579_4939_1_1068 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (ec76579_4939_1_90 p) ec76579_4939_1_505 → @Eq Real (ec76579_4939_1_90 p) (ec76579_4939_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_491 ec76579_4939_1_505) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P (ec76579_4939_1_39 p) (ec76579_4939_1_90 p) ec76579_4939_1_491 ec76579_4939_1_505 (ec76579_4939_1_1061 p c P)

private theorem ec76579_4939_1_1072 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (ec76579_4939_1_561 p c P) ec76579_4939_1_455 → @Eq Real (ec76579_4939_1_577 p c P) (ec76579_4939_1_561 p c P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_488 ec76579_4939_1_455) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_872 p c P (ec76579_4939_1_577 p c P) (ec76579_4939_1_561 p c P) ec76579_4939_1_488 ec76579_4939_1_455 (ec76579_4939_1_1066 p c P)

private theorem ec76579_4939_1_1074 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_249 (ec76579_4939_1_782 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_249 (ec76579_4939_1_102 p c) (ec76579_4939_1_782 p c P) (ec76579_4939_1_1065 p c P)

private theorem ec76579_4939_1_1076 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76579_4939_1_102 p c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_249) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_249 (ec76579_4939_1_102 p c) (ec76579_4939_1_782 p c P) (ec76579_4939_1_1065 p c P)

private theorem ec76579_4939_1_1080 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) (ec76579_4939_1_67 p c) ec76579_4939_1_503 → @Eq Real (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_484 ec76579_4939_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_872 p c P (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) ec76579_4939_1_484 ec76579_4939_1_503 (ec76579_4939_1_1076 p c P)

private theorem ec76579_4939_1_1085 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_245 (ec76579_4939_1_779 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_245 ec76579_4939_1_28 (ec76579_4939_1_779 p c P) (ec76579_4939_1_1074 p c P)

private theorem ec76579_4939_1_1099 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_231 (ec76579_4939_1_774 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_231 ec76579_4939_1_23 (ec76579_4939_1_774 p c P) (ec76579_4939_1_1085 p c P)

private theorem ec76579_4939_1_1106 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (ec76579_4939_1_561 p c P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_209) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_209 (ec76579_4939_1_561 p c P) (ec76579_4939_1_739 p c P) (ec76579_4939_1_1099 p c P)

private theorem ec76579_4939_1_1107 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_209 (ec76579_4939_1_739 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_209 (ec76579_4939_1_561 p c P) (ec76579_4939_1_739 p c P) (ec76579_4939_1_1099 p c P)

private theorem ec76579_4939_1_1117 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_202 (ec76579_4939_1_735 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_202 ec76579_4939_1_27 (ec76579_4939_1_735 p c P) (ec76579_4939_1_1107 p c P)

private theorem ec76579_4939_1_1127 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_4939_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_4939_1_351 ec76579_4939_1_188) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_867 p c P ec76579_4939_1_188 ec76579_4939_1_25 (ec76579_4939_1_732 p c P) (ec76579_4939_1_1117 p c P)

private theorem ec76579_4939_1_1129 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_188 (ec76579_4939_1_732 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_188 ec76579_4939_1_25 (ec76579_4939_1_732 p c P) (ec76579_4939_1_1117 p c P)

private theorem ec76579_4939_1_1133 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_90 p) (ec76579_4939_1_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_491 ec76579_4939_1_505) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1068 p c P (ec76579_4939_1_950 p c P)

private theorem ec76579_4939_1_1134 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_491 ec76579_4939_1_505) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1133 p c P (ec76579_4939_1_31 p)

private theorem ec76579_4939_1_1135 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76579_4939_1_864 p c P) ec76579_4939_1_233 ec76579_4939_1_431 → @Eq Real ec76579_4939_1_233 ec76579_4939_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_440 ec76579_4939_1_431) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_878 p c P ec76579_4939_1_25 ec76579_4939_1_233 ec76579_4939_1_440 ec76579_4939_1_431 (ec76579_4939_1_1127 p c P)

private theorem ec76579_4939_1_1136 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) ec76579_4939_1_233 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_173 ec76579_4939_1_233 (ec76579_4939_1_722 p c P) (ec76579_4939_1_1129 p c P)

private theorem ec76579_4939_1_1138 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_173 (ec76579_4939_1_722 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_173 ec76579_4939_1_233 (ec76579_4939_1_722 p c P) (ec76579_4939_1_1129 p c P)

private theorem ec76579_4939_1_1140 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_656) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_656 Bool.false (nat_lit 255) (ec76579_4939_1_1134 p c P)

private theorem ec76579_4939_1_1143 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P) ec76579_4939_1_138 (ec76579_4939_1_693 p c P) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_866 p c P ec76579_4939_1_138 (ec76579_4939_1_334 P) (ec76579_4939_1_693 p c P) (ec76579_4939_1_1138 p c P)

private theorem ec76579_4939_1_1148 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 47024) ec76579_4939_1_351 (ec76579_4939_1_860 p c P)) (ec76579_4939_1_236 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_4939_1_351 ec76579_4939_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_865 p c P ec76579_4939_1_110 (ec76579_4939_1_236 p) (ec76579_4939_1_682 p c P) (ec76579_4939_1_1143 p c P)

private theorem ec76579_4939_1_1151 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_102 p c) (ec76579_4939_1_67 p c) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_484 ec76579_4939_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1080 p c P (ec76579_4939_1_969 p c P)

private theorem ec76579_4939_1_1152 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_484 ec76579_4939_1_503) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1151 p c P (ec76579_4939_1_53 p c)

private theorem ec76579_4939_1_1162 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_650) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_650 Bool.false (nat_lit 255) (ec76579_4939_1_1152 p c P)

private theorem ec76579_4939_1_1175 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_654 ec76579_4939_1_600) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_654 ec76579_4939_1_600 Bool.false Bool.false (ec76579_4939_1_1162 p c P)

private theorem ec76579_4939_1_1198 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_577 p c P) (ec76579_4939_1_561 p c P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_488 ec76579_4939_1_455) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1072 p c P (ec76579_4939_1_1106 p c P)

private theorem ec76579_4939_1_1199 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_488 ec76579_4939_1_455) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1198 p c P (ec76579_4939_1_568 p c P).2

private theorem ec76579_4939_1_1200 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_637) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_637 Bool.false (nat_lit 255) (ec76579_4939_1_1199 p c P)

private theorem ec76579_4939_1_1204 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_659 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_640 ec76579_4939_1_659) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_640 ec76579_4939_1_659 Bool.false Bool.false (ec76579_4939_1_1200 p c P)

private theorem ec76579_4939_1_1211 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec76579_4939_1_236 p) (ec76579_4939_1_65 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_494 ec76579_4939_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1067 p c P (ec76579_4939_1_1148 p c P)

private theorem ec76579_4939_1_1212 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_494 ec76579_4939_1_409) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1211 p c P (ec76579_4939_1_182 p)

private theorem ec76579_4939_1_1214 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_622) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_622 Bool.false (nat_lit 255) (ec76579_4939_1_1212 p c P)

private theorem ec76579_4939_1_1216 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_631 ec76579_4939_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_631 ec76579_4939_1_724 Bool.false Bool.false (ec76579_4939_1_1214 p c P)

private theorem ec76579_4939_1_1219 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec76579_4939_1_233 ec76579_4939_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_440 ec76579_4939_1_431) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1135 p c P (ec76579_4939_1_1136 p c P)

private theorem ec76579_4939_1_1220 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_440 ec76579_4939_1_431) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1219 p c P ec76579_4939_1_259

private theorem ec76579_4939_1_1223 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.mul (Nat.succ (nat_lit 255)) ec76579_4939_1_584) Bool.false :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_870 p c P ec76579_4939_1_584 Bool.false (nat_lit 255) (ec76579_4939_1_1220 p c P)

private theorem ec76579_4939_1_1242 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_640 ec76579_4939_1_659) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1204 p c P (ec76579_4939_1_1140 p c P)

private theorem ec76579_4939_1_1252 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_680 ec76579_4939_1_731) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1010 p c P (ec76579_4939_1_1242 p c P)

private theorem ec76579_4939_1_1253 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) ec76579_4939_1_751 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_776 ec76579_4939_1_751) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_876 p c P ec76579_4939_1_776 ec76579_4939_1_751 Bool.false Bool.false (ec76579_4939_1_1252 p c P)

private theorem ec76579_4939_1_1254 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_654 ec76579_4939_1_600) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1175 p c P (ec76579_4939_1_1223 p c P)

private theorem ec76579_4939_1_1262 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_631 ec76579_4939_1_724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1216 p c P (ec76579_4939_1_1254 p c P)

private theorem ec76579_4939_1_1269_q846_oai :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76579_4939_1_864 p c P) (Nat.add ec76579_4939_1_776 ec76579_4939_1_751) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (c : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame p) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec76579_4939_1_1253 p c P (ec76579_4939_1_1262 p c P)

/-! ## Slope geometry -/

end Frame

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1269_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1269_q846_oai
