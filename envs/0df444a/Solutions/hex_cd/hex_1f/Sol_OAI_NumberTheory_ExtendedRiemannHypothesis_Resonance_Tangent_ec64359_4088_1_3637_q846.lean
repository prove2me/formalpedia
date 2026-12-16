-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3637_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T16:58:36.692486+00:00
-- url     : https://prove2.me/submissions/591bb8be-9be5-4a33-996c-8991d5e24a82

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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Data.Finset.Defs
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
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_3f.hex_54.Def_OAIQ846ER042

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

private theorem ec64359_4088_1_26 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

private theorem ec64359_4088_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_162 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_276 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)

private theorem ec64359_4088_1_282 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

private theorem ec64359_4088_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_78 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_78 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_492 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec64359_4088_1_384 ec64359_4088_1_87) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec64359_4088_1_87) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec64359_4088_1_87) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow ec64359_4088_1_384 ec64359_4088_1_87 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10))

private theorem ec64359_4088_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec64359_4088_1_391 (ec64359_4088_1_395 q p)) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec64359_4088_1_391 (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))

private theorem ec64359_4088_1_828 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_833 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_843 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_66 ec64359_4088_1_729 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729

private theorem ec64359_4088_1_1512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_261 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843

private theorem ec64359_4088_1_1965 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec64359_4088_1_66 ec64359_4088_1_729 (Nat.add ec64359_4088_1_279 ec64359_4088_1_385) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (nat_lit 0) (ec64359_4088_1_95 ec64359_4088_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec64359_4088_1_824) (ec64359_4088_1_828 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec64359_4088_1_824 ec64359_4088_1_279 ec64359_4088_1_385 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec64359_4088_1_824 ec64359_4088_1_203 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec64359_4088_1_824 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_109 (nat_lit 0) ec64359_4088_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec64359_4088_1_824) (ec64359_4088_1_833 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec64359_4088_1_824 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec64359_4088_1_109) ec64359_4088_1_549 ec64359_4088_1_186 ec64359_4088_1_204 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec64359_4088_1_824 ec64359_4088_1_109 ec64359_4088_1_116 (nat_lit 10000) (ec64359_4088_1_828 (nat_lit 1) ec64359_4088_1_109 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec64359_4088_1_1512)) (ec64359_4088_1_833 ec64359_4088_1_16 ec64359_4088_1_549 ec64359_4088_1_261 ec64359_4088_1_843) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec64359_4088_1_549 ec64359_4088_1_109 Bool.false (nat_lit 10000) (nat_lit 0) ec64359_4088_1_492)))

private theorem ec64359_4088_1_1971 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec64359_4088_1_549) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec64359_4088_1_549 (ec64359_4088_1_45 q p) (ec64359_4088_1_26 q p) ec64359_4088_1_1965

private theorem ec64359_4088_1_1972 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec64359_4088_1_45 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec64359_4088_1_549 (ec64359_4088_1_45 q p) ec64359_4088_1_1965 (ec64359_4088_1_26 q p)

private theorem ec64359_4088_1_1974 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_78) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_323 q p).1 (ec64359_4088_1_1972 q p)

private theorem ec64359_4088_1_1991 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1995 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1997 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_1998 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 43184) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 43184) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 43184) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)

private theorem ec64359_4088_1_2001 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2002 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2004 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2008 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2012 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_1999 q p P)

private theorem ec64359_4088_1_2019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_628 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec64359_4088_1_628 q p) (ec64359_4088_1_395 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec64359_4088_1_616 q p) (@Eq.refl Bool Bool.true)).1 (ec64359_4088_1_1974 q p)

private theorem ec64359_4088_1_2133 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_599 (ec64359_4088_1_1976 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P) (ec64359_4088_1_1997 q p P)

private theorem ec64359_4088_1_2144 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_578 (ec64359_4088_1_1964 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_578 (ec64359_4088_1_416 q p) (ec64359_4088_1_1964 q p P) (ec64359_4088_1_2133 q p P)

private theorem ec64359_4088_1_2177 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_568) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P) (ec64359_4088_1_2144 q p P)

private theorem ec64359_4088_1_2179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) ec64359_4088_1_50 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_568) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P) (ec64359_4088_1_2144 q p P)

private theorem ec64359_4088_1_2180 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_568 (ec64359_4088_1_1951 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_568 ec64359_4088_1_50 (ec64359_4088_1_1951 q p P) (ec64359_4088_1_2144 q p P)

private theorem ec64359_4088_1_2221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) ec64359_4088_1_56 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_553) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_553 ec64359_4088_1_56 (ec64359_4088_1_1943 q p P) (ec64359_4088_1_2180 q p P)

private theorem ec64359_4088_1_2222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_553 (ec64359_4088_1_1943 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_553 ec64359_4088_1_56 (ec64359_4088_1_1943 q p P) (ec64359_4088_1_2180 q p P)

private theorem ec64359_4088_1_2263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_538 (ec64359_4088_1_1940 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_538 (ec64359_4088_1_450 q p) (ec64359_4088_1_1940 q p P) (ec64359_4088_1_2222 q p P)

private theorem ec64359_4088_1_2307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_50 ec64359_4088_1_96 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1178 ec64359_4088_1_1121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2010 q p P ec64359_4088_1_96 ec64359_4088_1_50 ec64359_4088_1_1178 ec64359_4088_1_1121 (ec64359_4088_1_2004 q p P ec64359_4088_1_57 ec64359_4088_1_1164 (nat_lit 4) (ec64359_4088_1_1991 q p P ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P) (ec64359_4088_1_1997 q p P))) (ec64359_4088_1_2179 q p P)

private theorem ec64359_4088_1_2308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1178 ec64359_4088_1_1121) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2307 q p P ec64359_4088_1_162

private theorem ec64359_4088_1_2320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_536 (ec64359_4088_1_1939 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_536 (ec64359_4088_1_613 P) (ec64359_4088_1_1939 q p P) (ec64359_4088_1_2263 q p P)

private theorem ec64359_4088_1_2345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1538) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1538 Bool.false (nat_lit 191) (ec64359_4088_1_2308 q p P)

private theorem ec64359_4088_1_2380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_508 (ec64359_4088_1_1936 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_508 (ec64359_4088_1_419 q p) (ec64359_4088_1_1936 q p P) (ec64359_4088_1_2320 q p P)

private theorem ec64359_4088_1_2382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_419 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_508) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_508 (ec64359_4088_1_419 q p) (ec64359_4088_1_1936 q p P) (ec64359_4088_1_2320 q p P)

private theorem ec64359_4088_1_2395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) ec64359_4088_1_55 ec64359_4088_1_915 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_419 q p) ec64359_4088_1_55) (Nat.add ec64359_4088_1_1046 ec64359_4088_1_915) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2012 q p P (ec64359_4088_1_419 q p) ec64359_4088_1_55 ec64359_4088_1_1046 ec64359_4088_1_915 (ec64359_4088_1_2382 q p P)

private theorem ec64359_4088_1_2421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_491 (ec64359_4088_1_1901 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_491 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1901 q p P) (ec64359_4088_1_2380 q p P)

private theorem ec64359_4088_1_2464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_475) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P) (ec64359_4088_1_2421 q p P)

private theorem ec64359_4088_1_2468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_475 (ec64359_4088_1_1878 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_475 (ec64359_4088_1_72 q p) (ec64359_4088_1_1878 q p P) (ec64359_4088_1_2421 q p P)

private theorem ec64359_4088_1_2527 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_461 (ec64359_4088_1_1860 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_461 (ec64359_4088_1_418 q p) (ec64359_4088_1_1860 q p P) (ec64359_4088_1_2468 q p P)

private theorem ec64359_4088_1_2562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_439 (ec64359_4088_1_1850 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_439 ec64359_4088_1_560 (ec64359_4088_1_1850 q p P) (ec64359_4088_1_2527 q p P)

private theorem ec64359_4088_1_2567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_560) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_439) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_439 ec64359_4088_1_560 (ec64359_4088_1_1850 q p P) (ec64359_4088_1_2527 q p P)

private theorem ec64359_4088_1_2591 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_72 q p) ec64359_4088_1_987 → @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_932 ec64359_4088_1_987) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P ec64359_4088_1_560 (ec64359_4088_1_72 q p) ec64359_4088_1_932 ec64359_4088_1_987 (ec64359_4088_1_2567 q p P)

private theorem ec64359_4088_1_2601 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P) (ec64359_4088_1_2562 q p P)

private theorem ec64359_4088_1_2603 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) ec64359_4088_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_620 ec64359_4088_1_411) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1998 q p P ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P) (ec64359_4088_1_2562 q p P)

private theorem ec64359_4088_1_2604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_411 (ec64359_4088_1_1846 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_411 ec64359_4088_1_55 (ec64359_4088_1_1846 q p P) (ec64359_4088_1_2562 q p P)

private theorem ec64359_4088_1_2630 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec64359_4088_1_55)) (Nat.mul (nat_lit 4) ec64359_4088_1_912) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2004 q p P ec64359_4088_1_55 ec64359_4088_1_912 (nat_lit 4) (ec64359_4088_1_2601 q p P)

private theorem ec64359_4088_1_2641 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_664 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_379) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P) (ec64359_4088_1_2604 q p P)

private theorem ec64359_4088_1_2642 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_379 (ec64359_4088_1_1837 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_379 (ec64359_4088_1_664 q p) (ec64359_4088_1_1837 q p P) (ec64359_4088_1_2604 q p P)

private theorem ec64359_4088_1_2662 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_50) ec64359_4088_1_1123 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_942 ec64359_4088_1_1123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec64359_4088_1_1999 q p P) ec64359_4088_1_102 ec64359_4088_1_50 ec64359_4088_1_942 ec64359_4088_1_1123 (ec64359_4088_1_2630 q p P)

private theorem ec64359_4088_1_2677 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (ec64359_4088_1_477 q p) ec64359_4088_1_1367 → @Eq Real (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_902 ec64359_4088_1_1367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2013 q p P (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) ec64359_4088_1_902 ec64359_4088_1_1367 (ec64359_4088_1_2641 q p P)

private theorem ec64359_4088_1_2696 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_367 (ec64359_4088_1_1784 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_367 (ec64359_4088_1_1183 q p P) (ec64359_4088_1_1784 q p P) (ec64359_4088_1_2642 q p P)

private theorem ec64359_4088_1_2730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_350 (ec64359_4088_1_1774 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_350 (ec64359_4088_1_420 q p) (ec64359_4088_1_1774 q p P) (ec64359_4088_1_2696 q p P)

private theorem ec64359_4088_1_2780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_290 (ec64359_4088_1_1762 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_290 (ec64359_4088_1_454 q p) (ec64359_4088_1_1762 q p P) (ec64359_4088_1_2730 q p P)

private theorem ec64359_4088_1_2825 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P) ec64359_4088_1_243 (ec64359_4088_1_1749 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1995 q p P ec64359_4088_1_243 (ec64359_4088_1_458 q p) (ec64359_4088_1_1749 q p P) (ec64359_4088_1_2780 q p P)

private theorem ec64359_4088_1_2855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 43184) ec64359_4088_1_620 (ec64359_4088_1_1984 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_620 ec64359_4088_1_210) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_1991 q p P ec64359_4088_1_210 ec64359_4088_1_403 (ec64359_4088_1_1737 q p P) (ec64359_4088_1_2825 q p P)

private theorem ec64359_4088_1_2878 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec64359_4088_1_102 ec64359_4088_1_50)) (Nat.add ec64359_4088_1_942 ec64359_4088_1_1123) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2662 q p P (ec64359_4088_1_2177 q p P)

private theorem ec64359_4088_1_2880 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec64359_4088_1_403)) (Nat.mul (nat_lit 594) ec64359_4088_1_764) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2004 q p P ec64359_4088_1_403 ec64359_4088_1_764 (nat_lit 594) (ec64359_4088_1_2855 q p P)

private theorem ec64359_4088_1_2939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) ec64359_4088_1_56 ec64359_4088_1_1104 → @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1425 ec64359_4088_1_1104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2010 q p P ec64359_4088_1_265 ec64359_4088_1_56 ec64359_4088_1_1425 ec64359_4088_1_1104 (ec64359_4088_1_2878 q p P)

private theorem ec64359_4088_1_2942 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) ec64359_4088_1_90 ec64359_4088_1_1170 → @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_788 ec64359_4088_1_1170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2002 q p P ec64359_4088_1_436 ec64359_4088_1_90 ec64359_4088_1_788 ec64359_4088_1_1170 (ec64359_4088_1_2880 q p P)

private theorem ec64359_4088_1_3078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_436 ec64359_4088_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_788 ec64359_4088_1_1170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2942 q p P (ec64359_4088_1_2008 q p P ec64359_4088_1_57 ec64359_4088_1_1162 (nat_lit 256) (ec64359_4088_1_1998 q p P ec64359_4088_1_599 ec64359_4088_1_57 (ec64359_4088_1_1976 q p P) (ec64359_4088_1_1997 q p P)))

private theorem ec64359_4088_1_3080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_788 ec64359_4088_1_1170) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3078 q p P ec64359_4088_1_282

private theorem ec64359_4088_1_3117 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_1999 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_419 q p) ec64359_4088_1_55) (Nat.add ec64359_4088_1_1046 ec64359_4088_1_915) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2395 q p P (ec64359_4088_1_2603 q p P)

private theorem ec64359_4088_1_3120 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 2)) ec64359_4088_1_1388) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1388 Bool.false (nat_lit 2) (ec64359_4088_1_3080 q p P)

private theorem ec64359_4088_1_3158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1704 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1405 ec64359_4088_1_1704) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1405 ec64359_4088_1_1704 Bool.false Bool.false (ec64359_4088_1_3120 q p P)

private theorem ec64359_4088_1_3174 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec64359_4088_1_560 (ec64359_4088_1_72 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_932 ec64359_4088_1_987) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2591 q p P (ec64359_4088_1_2464 q p P)

private theorem ec64359_4088_1_3200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_932 ec64359_4088_1_987) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3174 q p P (ec64359_4088_1_1971 q p)

private theorem ec64359_4088_1_3208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_56 ec64359_4088_1_265 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1425 ec64359_4088_1_1104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2939 q p P (ec64359_4088_1_2221 q p P)

private theorem ec64359_4088_1_3210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1425 ec64359_4088_1_1104) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3208 q p P ec64359_4088_1_276

private theorem ec64359_4088_1_3219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1356) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1356 Bool.false (nat_lit 191) (ec64359_4088_1_3200 q p P)

private theorem ec64359_4088_1_3224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 191)) ec64359_4088_1_1618) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1618 Bool.false (nat_lit 191) (ec64359_4088_1_3210 q p P)

private theorem ec64359_4088_1_3231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1608 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1375 ec64359_4088_1_1608) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1375 ec64359_4088_1_1608 Bool.false Bool.false (ec64359_4088_1_3219 q p P)

private theorem ec64359_4088_1_3257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1627 ec64359_4088_1_1559) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1627 ec64359_4088_1_1559 Bool.false Bool.false (ec64359_4088_1_3224 q p P)

private theorem ec64359_4088_1_3406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1627 ec64359_4088_1_1559) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3257 q p P (ec64359_4088_1_2345 q p P)

private theorem ec64359_4088_1_3414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1718 ec64359_4088_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1718 ec64359_4088_1_1765 Bool.false Bool.false (ec64359_4088_1_3406 q p P)

private theorem ec64359_4088_1_3425 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_664 q p) (ec64359_4088_1_477 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_902 ec64359_4088_1_1367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2677 q p P (ec64359_4088_1_3117 q p P)

private theorem ec64359_4088_1_3428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_902 ec64359_4088_1_1367) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3425 q p P (ec64359_4088_1_2019 q p)

private theorem ec64359_4088_1_3432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.mul (Nat.succ (nat_lit 63)) ec64359_4088_1_1602) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2018 q p P ec64359_4088_1_1602 Bool.false (nat_lit 63) (ec64359_4088_1_3428 q p P)

private theorem ec64359_4088_1_3580 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1375 ec64359_4088_1_1608) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3231 q p P (ec64359_4088_1_3432 q p P)

private theorem ec64359_4088_1_3602 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1405 ec64359_4088_1_1704) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3158 q p P (ec64359_4088_1_3580 q p P)

private theorem ec64359_4088_1_3636 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1718 ec64359_4088_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3414 q p P (ec64359_4088_1_3602 q p P)

private theorem ec64359_4088_1_3637_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) ec64359_4088_1_1909 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_1999 q p P) (Nat.add ec64359_4088_1_1900 ec64359_4088_1_1909) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2001 q p P ec64359_4088_1_1900 ec64359_4088_1_1909 Bool.false Bool.true (ec64359_4088_1_3636 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3637_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3637_q846_oai
