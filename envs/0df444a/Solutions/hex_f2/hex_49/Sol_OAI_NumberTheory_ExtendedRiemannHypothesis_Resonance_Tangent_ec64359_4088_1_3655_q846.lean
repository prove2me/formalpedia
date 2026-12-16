-- Prove2me | solution 1 for OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3655_q846
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T17:08:41.309714+00:00
-- url     : https://prove2.me/submissions/b3210d09-0d61-43e0-981d-ad1e8a8c74d8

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

private theorem ec64359_4088_1_59 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec64359_4088_1_45 q p)

private theorem ec64359_4088_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_58 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_45 q p) → @LE.le Real Real.instLE (ec64359_4088_1_45 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_59 q p ec64359_4088_1_79 (@Eq.refl Bool Bool.true)).2

private theorem ec64359_4088_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_79)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_324 q p).2.1

private theorem ec64359_4088_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec64359_4088_1_45 q p) ec64359_4088_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec64359_4088_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_45 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_322 q p).2.1

private theorem ec64359_4088_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_398 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_398 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_398 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_398 q p)

private theorem ec64359_4088_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (And (@LT.lt Real Real.instLT (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec64359_4088_1_395 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (@LE.le Real Real.instLE (ec64359_4088_1_395 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec64359_4088_1_395 q p)

private theorem ec64359_4088_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_398 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_398 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_417 q p).1

private theorem ec64359_4088_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec64359_4088_1_395 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec64359_4088_1_395 q p))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec64359_4088_1_421 q p).1

private theorem ec64359_4088_1_1338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)

private theorem ec64359_4088_1_2043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2552922148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2552922148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2552922148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2054 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)

private theorem ec64359_4088_1_2066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2093 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2094 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec64359_4088_1_2051 q p P)

private theorem ec64359_4088_1_2114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_72 q p)) ec64359_4088_1_1022 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec64359_4088_1_72 q p))) (Nat.mul n ec64359_4088_1_1022) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2066 q p P (ec64359_4088_1_72 q p) ec64359_4088_1_1022

private theorem ec64359_4088_1_2139 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_605 (ec64359_4088_1_2021 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_605 ec64359_4088_1_57 (ec64359_4088_1_2021 q p P) (ec64359_4088_1_2054 q p P)

private theorem ec64359_4088_1_2150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_580 (ec64359_4088_1_1986 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_580 (ec64359_4088_1_416 q p) (ec64359_4088_1_1986 q p P) (ec64359_4088_1_2139 q p P)

private theorem ec64359_4088_1_2169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_131 q p) ec64359_4088_1_1054 → @Eq Real (ec64359_4088_1_416 q p) (ec64359_4088_1_131 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1144 ec64359_4088_1_1054) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2094 q p P (ec64359_4088_1_416 q p) (ec64359_4088_1_131 q p) ec64359_4088_1_1144 ec64359_4088_1_1054 (ec64359_4088_1_2043 q p P ec64359_4088_1_580 (ec64359_4088_1_416 q p) (ec64359_4088_1_1986 q p P) (ec64359_4088_1_2139 q p P))

private theorem ec64359_4088_1_2192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_566 (ec64359_4088_1_1979 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_566 ec64359_4088_1_50 (ec64359_4088_1_1979 q p P) (ec64359_4088_1_2150 q p P)

private theorem ec64359_4088_1_2246 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_557 (ec64359_4088_1_1967 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_557 (ec64359_4088_1_450 q p) (ec64359_4088_1_1967 q p P) (ec64359_4088_1_2192 q p P)

private theorem ec64359_4088_1_2283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_539 (ec64359_4088_1_1962 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_539 ec64359_4088_1_56 (ec64359_4088_1_1962 q p P) (ec64359_4088_1_2246 q p P)

private theorem ec64359_4088_1_2347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_534 (ec64359_4088_1_1946 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_534 (ec64359_4088_1_419 q p) (ec64359_4088_1_1946 q p P) (ec64359_4088_1_2283 q p P)

private theorem ec64359_4088_1_2354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_419 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_534) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_534 (ec64359_4088_1_419 q p) (ec64359_4088_1_1946 q p P) (ec64359_4088_1_2283 q p P)

private theorem ec64359_4088_1_2410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_518 (ec64359_4088_1_1928 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_518 (ec64359_4088_1_1669 q p P) (ec64359_4088_1_1928 q p P) (ec64359_4088_1_2347 q p P)

private theorem ec64359_4088_1_2441 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_496 (ec64359_4088_1_1922 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P) (ec64359_4088_1_2410 q p P)

private theorem ec64359_4088_1_2450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_72 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_496) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P) (ec64359_4088_1_2410 q p P)

private theorem ec64359_4088_1_2452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_72 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_496) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_496 (ec64359_4088_1_72 q p) (ec64359_4088_1_1922 q p P) (ec64359_4088_1_2410 q p P)

private theorem ec64359_4088_1_2476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec64359_4088_1_72 q p)) (Nat.mul (nat_lit 40) ec64359_4088_1_1027) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2071 q p P (ec64359_4088_1_72 q p) ec64359_4088_1_1027 (nat_lit 40) (ec64359_4088_1_2450 q p P)

private theorem ec64359_4088_1_2482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45) (ec64359_4088_1_72 q p))) (Nat.mul (nat_lit 45) ec64359_4088_1_1022) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2114 q p P (nat_lit 45) (ec64359_4088_1_2452 q p P)

private theorem ec64359_4088_1_2520 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_471 (ec64359_4088_1_1916 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_471 ec64359_4088_1_560 (ec64359_4088_1_1916 q p P) (ec64359_4088_1_2441 q p P)

private theorem ec64359_4088_1_2538 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_420 q p) ec64359_4088_1_917 → @Eq Real (ec64359_4088_1_420 q p) (ec64359_4088_1_150 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1043 ec64359_4088_1_917) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2103 q p P (ec64359_4088_1_150 q p) (ec64359_4088_1_420 q p) ec64359_4088_1_1043 ec64359_4088_1_917 (ec64359_4088_1_2482 q p P)

private theorem ec64359_4088_1_2574 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) ec64359_4088_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_459) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_459 ec64359_4088_1_55 (ec64359_4088_1_1914 q p P) (ec64359_4088_1_2520 q p P)

private theorem ec64359_4088_1_2578 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_459 (ec64359_4088_1_1914 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_459 ec64359_4088_1_55 (ec64359_4088_1_1914 q p P) (ec64359_4088_1_2520 q p P)

private theorem ec64359_4088_1_2619 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_440 (ec64359_4088_1_1894 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_440 (ec64359_4088_1_938 q p P) (ec64359_4088_1_1894 q p P) (ec64359_4088_1_2578 q p P)

private theorem ec64359_4088_1_2647 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_420 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_405) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_405 (ec64359_4088_1_420 q p) (ec64359_4088_1_1868 q p P) (ec64359_4088_1_2619 q p P)

private theorem ec64359_4088_1_2650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_405 (ec64359_4088_1_1868 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_405 (ec64359_4088_1_420 q p) (ec64359_4088_1_1868 q p P) (ec64359_4088_1_2619 q p P)

private theorem ec64359_4088_1_2652 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_420 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_405) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_405 (ec64359_4088_1_420 q p) (ec64359_4088_1_1868 q p P) (ec64359_4088_1_2619 q p P)

private theorem ec64359_4088_1_2683 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_416 q p) (ec64359_4088_1_131 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1144 ec64359_4088_1_1054) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2169 q p P (ec64359_4088_1_2476 q p P)

private theorem ec64359_4088_1_2688 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1144 ec64359_4088_1_1054) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2683 q p P (ec64359_4088_1_325 q p)

private theorem ec64359_4088_1_2710 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_382 (ec64359_4088_1_1852 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_382 (ec64359_4088_1_595 P) (ec64359_4088_1_1852 q p P) (ec64359_4088_1_2650 q p P)

private theorem ec64359_4088_1_2715 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_595 P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_382) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_382 (ec64359_4088_1_595 P) (ec64359_4088_1_1852 q p P) (ec64359_4088_1_2650 q p P)

private theorem ec64359_4088_1_2725 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 131071)) ec64359_4088_1_1497) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1497 Bool.false (nat_lit 131071) (ec64359_4088_1_2688 q p P)

private theorem ec64359_4088_1_2765 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_362 (ec64359_4088_1_1839 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_362 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1839 q p P) (ec64359_4088_1_2710 q p P)

private theorem ec64359_4088_1_2767 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (ec64359_4088_1_1182 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec64359_4088_1_619 ec64359_4088_1_362) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2052 q p P ec64359_4088_1_362 (ec64359_4088_1_1182 q p P) (ec64359_4088_1_1839 q p P) (ec64359_4088_1_2710 q p P)

private theorem ec64359_4088_1_2774 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1666 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1508 ec64359_4088_1_1666) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1508 ec64359_4088_1_1666 Bool.false Bool.false (ec64359_4088_1_2725 q p P)

private theorem ec64359_4088_1_2796 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_595 P) ec64359_4088_1_895 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)) (Nat.add ec64359_4088_1_888 ec64359_4088_1_895) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2095 q p P (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P) ec64359_4088_1_888 ec64359_4088_1_895 (ec64359_4088_1_2767 q p P)

private theorem ec64359_4088_1_2805 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_333 (ec64359_4088_1_1816 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_333 (ec64359_4088_1_454 q p) (ec64359_4088_1_1816 q p P) (ec64359_4088_1_2765 q p P)

private theorem ec64359_4088_1_2810 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_454 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_333) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_333 (ec64359_4088_1_454 q p) (ec64359_4088_1_1816 q p P) (ec64359_4088_1_2765 q p P)

private theorem ec64359_4088_1_2832 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_441 q p) ec64359_4088_1_1073 → @Eq Real (ec64359_4088_1_454 q p) (ec64359_4088_1_441 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_867 ec64359_4088_1_1073) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2094 q p P (ec64359_4088_1_454 q p) (ec64359_4088_1_441 q p) ec64359_4088_1_867 ec64359_4088_1_1073 (ec64359_4088_1_2810 q p P)

private theorem ec64359_4088_1_2848 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_314 (ec64359_4088_1_1793 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_314 (ec64359_4088_1_458 q p) (ec64359_4088_1_1793 q p P) (ec64359_4088_1_2805 q p P)

private theorem ec64359_4088_1_2852 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_458 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_314) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_314 (ec64359_4088_1_458 q p) (ec64359_4088_1_1793 q p P) (ec64359_4088_1_2805 q p P)

private theorem ec64359_4088_1_2892 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_432 q p) ec64359_4088_1_925 → @Eq Real (ec64359_4088_1_458 q p) (ec64359_4088_1_432 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_832 ec64359_4088_1_925) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2094 q p P (ec64359_4088_1_458 q p) (ec64359_4088_1_432 q p) ec64359_4088_1_832 ec64359_4088_1_925 (ec64359_4088_1_2852 q p P)

private theorem ec64359_4088_1_2910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_269 (ec64359_4088_1_1790 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_269 ec64359_4088_1_403 (ec64359_4088_1_1790 q p P) (ec64359_4088_1_2848 q p P)

private theorem ec64359_4088_1_2920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec64359_4088_1_403) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_269) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_269 ec64359_4088_1_403 (ec64359_4088_1_1790 q p P) (ec64359_4088_1_2848 q p P)

private theorem ec64359_4088_1_2963 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) ec64359_4088_1_55 ec64359_4088_1_964 → @Eq Real ec64359_4088_1_55 ec64359_4088_1_403 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_810 ec64359_4088_1_964) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2103 q p P ec64359_4088_1_403 ec64359_4088_1_55 ec64359_4088_1_810 ec64359_4088_1_964 (ec64359_4088_1_2920 q p P)

private theorem ec64359_4088_1_2985 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_176 (ec64359_4088_1_1732 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_176 (ec64359_4088_1_1377 q p P) (ec64359_4088_1_1732 q p P) (ec64359_4088_1_2910 q p P)

private theorem ec64359_4088_1_3032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_134 (ec64359_4088_1_1707 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_134 (ec64359_4088_1_766 q p) (ec64359_4088_1_1707 q p P) (ec64359_4088_1_2985 q p P)

private theorem ec64359_4088_1_3065 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P) ec64359_4088_1_77 (ec64359_4088_1_1469 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2044 q p P ec64359_4088_1_77 (ec64359_4088_1_1596 q p P) (ec64359_4088_1_1469 q p P) (ec64359_4088_1_3032 q p P)

private theorem ec64359_4088_1_3092 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2552922148) ec64359_4088_1_619 (ec64359_4088_1_2029 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec64359_4088_1_1361 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec64359_4088_1_619 ec64359_4088_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2043 q p P ec64359_4088_1_41 (ec64359_4088_1_1361 q p P) ec64359_4088_1_256 (ec64359_4088_1_3065 q p P)

private theorem ec64359_4088_1_3142 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (ec64359_4088_1_1341 q p P) ec64359_4088_1_1294 → @Eq Real (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1341 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_680 ec64359_4088_1_1294) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2094 q p P (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1341 q p P) ec64359_4088_1_680 ec64359_4088_1_1294 (ec64359_4088_1_3092 q p P)

private theorem ec64359_4088_1_3251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_454 q p) (ec64359_4088_1_441 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_867 ec64359_4088_1_1073) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2832 q p P (ec64359_4088_1_2354 q p P)

private theorem ec64359_4088_1_3255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_867 ec64359_4088_1_1073) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3251 q p P (ec64359_4088_1_423 q p)

private theorem ec64359_4088_1_3263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_420 q p) (ec64359_4088_1_150 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1043 ec64359_4088_1_917) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2538 q p P (ec64359_4088_1_2652 q p P)

private theorem ec64359_4088_1_3264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1043 ec64359_4088_1_917) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3263 q p P (ec64359_4088_1_326 q p)

private theorem ec64359_4088_1_3280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 131071)) ec64359_4088_1_1350) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1350 Bool.false (nat_lit 131071) (ec64359_4088_1_3255 q p P)

private theorem ec64359_4088_1_3281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 131071)) ec64359_4088_1_1372) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1372 Bool.false (nat_lit 131071) (ec64359_4088_1_3264 q p P)

private theorem ec64359_4088_1_3293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1641 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1363 ec64359_4088_1_1641) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1363 ec64359_4088_1_1641 Bool.false Bool.false (ec64359_4088_1_3280 q p P)

private theorem ec64359_4088_1_3298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1313 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1381 ec64359_4088_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1381 ec64359_4088_1_1313 Bool.false Bool.false (ec64359_4088_1_3281 q p P)

private theorem ec64359_4088_1_3338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec64359_4088_1_55 ec64359_4088_1_403 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_810 ec64359_4088_1_964) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2963 q p P (ec64359_4088_1_2574 q p P)

private theorem ec64359_4088_1_3341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_810 ec64359_4088_1_964) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3338 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

private theorem ec64359_4088_1_3360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec64359_4088_1_2051 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec64359_4088_1_1182 q p P) (ec64359_4088_1_595 P)) (Nat.add ec64359_4088_1_888 ec64359_4088_1_895) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2796 q p P (ec64359_4088_1_2715 q p P)

private theorem ec64359_4088_1_3366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 65535999)) ec64359_4088_1_1295) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1295 Bool.false (nat_lit 65535999) (ec64359_4088_1_3341 q p P)

private theorem ec64359_4088_1_3382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_458 q p) (ec64359_4088_1_432 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_832 ec64359_4088_1_925) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2892 q p P (ec64359_4088_1_2647 q p P)

private theorem ec64359_4088_1_3390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_832 ec64359_4088_1_925) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3382 q p P (ec64359_4088_1_422 q p)

private theorem ec64359_4088_1_3400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 131071)) ec64359_4088_1_1289) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1289 Bool.false (nat_lit 131071) (ec64359_4088_1_3390 q p P)

private theorem ec64359_4088_1_3513 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec64359_4088_1_1361 q p P) (ec64359_4088_1_1341 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_680 ec64359_4088_1_1294) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3142 q p P (ec64359_4088_1_3360 q p P)

private theorem ec64359_4088_1_3519 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_680 ec64359_4088_1_1294) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3513 q p P (ec64359_4088_1_1338 q p P)

private theorem ec64359_4088_1_3528 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.mul (Nat.succ (nat_lit 1)) ec64359_4088_1_1553) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2070 q p P ec64359_4088_1_1553 Bool.false (nat_lit 1) (ec64359_4088_1_3519 q p P)

private theorem ec64359_4088_1_3539 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1307 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1568 ec64359_4088_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1568 ec64359_4088_1_1307 Bool.false Bool.false (ec64359_4088_1_3528 q p P)

private theorem ec64359_4088_1_3563 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1381 ec64359_4088_1_1313) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3298 q p P (ec64359_4088_1_3366 q p P)

private theorem ec64359_4088_1_3607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1363 ec64359_4088_1_1641) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3293 q p P (ec64359_4088_1_3563 q p P)

private theorem ec64359_4088_1_3612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1568 ec64359_4088_1_1307) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3539 q p P (ec64359_4088_1_3400 q p P)

private theorem ec64359_4088_1_3617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1508 ec64359_4088_1_1666) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2774 q p P (ec64359_4088_1_3612 q p P)

private theorem ec64359_4088_1_3622 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) ec64359_4088_1_1727 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1754 ec64359_4088_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_2093 q p P ec64359_4088_1_1754 ec64359_4088_1_1727 Bool.false Bool.false (ec64359_4088_1_3617 q p P)

private theorem ec64359_4088_1_3655_q846_oai :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec64359_4088_1_2051 q p P) (Nat.add ec64359_4088_1_1754 ec64359_4088_1_1727) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec64359_4088_1_3622 q p P (ec64359_4088_1_3607 q p P)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

theorem solution : type_of% @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3655_q846_oai := @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ec64359_4088_1_3655_q846_oai
