-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4037_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:34:32.35625+00:00
-- url     : https://prove2.me/submissions/bd92656f-0afe-4128-b440-c4574f643dbe

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_71.hex_1e.Def_OAIQ842AE010
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Price_Budget
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Price
open ABC
open Real (log)

variable (p : Params)

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_91 p)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_55 p ec59007_1512_1_100 ((by decide +kernel))

private theorem ec59007_1512_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_343 p).2

private theorem ec59007_1512_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_72 ((by decide +kernel))).2

private theorem ec59007_1512_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_100)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_100 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_345 p).2.1

private theorem ec59007_1512_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_109)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_109 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_72)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_72 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_346 p).2.1

private theorem ec59007_1512_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_102 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_344 p).2.1

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_102 ((by decide +kernel))).2

private theorem ec59007_1512_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_420 p).2.1

private theorem ec59007_1512_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_96 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_421 p).2.1

private theorem ec59007_1512_1_2255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221820436480) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221820436480) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221820436480) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)

private theorem ec59007_1512_1_2261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_59 p) ec59007_1512_1_1165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_59 p)) (Nat.mul n ec59007_1512_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2267 p c i (ec59007_1512_1_59 p) ec59007_1512_1_1165

private theorem ec59007_1512_1_2278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) ec59007_1512_1_1162 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_59 p))) (Nat.mul n ec59007_1512_1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_59 p) ec59007_1512_1_1162

private theorem ec59007_1512_1_2281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) ec59007_1512_1_1397 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_163 p))) (Nat.mul n ec59007_1512_1_1397) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_163 p) ec59007_1512_1_1397

private theorem ec59007_1512_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_866 (ec59007_1512_1_2224 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i)

private theorem ec59007_1512_1_2379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i)

private theorem ec59007_1512_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_841 (ec59007_1512_1_2216 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i)

private theorem ec59007_1512_1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_807) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_807 (ec59007_1512_1_2194 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p))) (Nat.mul (nat_lit 300) ec59007_1512_1_1380) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_155 p) ec59007_1512_1_1380 (nat_lit 300) (ec59007_1512_1_2413 p c i)

private theorem ec59007_1512_1_2451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_795) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_795 (ec59007_1512_1_2184 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_529 p) ec59007_1512_1_1365 → @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1383 ec59007_1512_1_1365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_1383 ec59007_1512_1_1365 (ec59007_1512_1_2432 p c i)

private theorem ec59007_1512_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1401 ec59007_1512_1_1389) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_263 p) (ec59007_1512_1_531 p) ec59007_1512_1_1401 ec59007_1512_1_1389 (ec59007_1512_1_2281 p c i (nat_lit 10000) (ec59007_1512_1_2379 p c i)) (ec59007_1512_1_2255 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i))

private theorem ec59007_1512_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1401 ec59007_1512_1_1389) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2480 p c i (ec59007_1512_1_428 p)

private theorem ec59007_1512_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_782 (ec59007_1512_1_2177 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 1584842932223999)) ec59007_1512_1_1836) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1836 Bool.false (nat_lit 1584842932223999) (ec59007_1512_1_2481 p c i)

private theorem ec59007_1512_1_2525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_768 (ec59007_1512_1_2170 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2548 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_138 p) ec59007_1512_1_1169 → @Eq Real (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1339 ec59007_1512_1_1169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2263 p c i (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) ec59007_1512_1_1339 ec59007_1512_1_1169 (ec59007_1512_1_2525 p c i)

private theorem ec59007_1512_1_2563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_759) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i) (ec59007_1512_1_2526 p c i)

private theorem ec59007_1512_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_759 (ec59007_1512_1_2160 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i) (ec59007_1512_1_2526 p c i)

private theorem ec59007_1512_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_747 (ec59007_1512_1_2148 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i) (ec59007_1512_1_2564 p c i)

private theorem ec59007_1512_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_730 (ec59007_1512_1_2139 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i) (ec59007_1512_1_2593 p c i)

private theorem ec59007_1512_1_2626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1383 ec59007_1512_1_1365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2461 p c i (ec59007_1512_1_2451 p c i)

private theorem ec59007_1512_1_2627 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1383 ec59007_1512_1_1365) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2626 p c i (ec59007_1512_1_429 p)

private theorem ec59007_1512_1_2648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1811) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1811 Bool.false (nat_lit 65535) (ec59007_1512_1_2627 p c i)

private theorem ec59007_1512_1_2649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_710) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_710 (ec59007_1512_1_2129 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_130 p) ec59007_1512_1_1173 → @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1265 ec59007_1512_1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2263 p c i (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) ec59007_1512_1_1265 ec59007_1512_1_1173 (ec59007_1512_1_2649 p c i)

private theorem ec59007_1512_1_2668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1840 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1819 ec59007_1512_1_1840) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1819 ec59007_1512_1_1840 Bool.false Bool.false (ec59007_1512_1_2648 p c i)

private theorem ec59007_1512_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_685 (ec59007_1512_1_2119 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_668 (ec59007_1512_1_2096 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_643 (ec59007_1512_1_2076 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_625) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_625 (ec59007_1512_1_2068 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_51 p))) (Nat.mul (nat_lit 3) ec59007_1512_1_1184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i (ec59007_1512_1_51 p) ec59007_1512_1_1184 (nat_lit 3) (ec59007_1512_1_2757 p c i)

private theorem ec59007_1512_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_603 (ec59007_1512_1_2057 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_603) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_493 p) ec59007_1512_1_1176 → @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1213 ec59007_1512_1_1176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_140 p) (ec59007_1512_1_493 p) ec59007_1512_1_1213 ec59007_1512_1_1176 (ec59007_1512_1_2771 p c i)

private theorem ec59007_1512_1_2799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_589 (ec59007_1512_1_2045 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2801 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_589) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2819 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 300) ec59007_1512_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2277 p c i (nat_lit 300) (ec59007_1512_1_2801 p c i)

private theorem ec59007_1512_1_2820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 1000) ec59007_1512_1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2278 p c i (nat_lit 1000) (ec59007_1512_1_2799 p c i)

private theorem ec59007_1512_1_2821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 5) ec59007_1512_1_1165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2277 p c i (nat_lit 5) (ec59007_1512_1_2801 p c i)

private theorem ec59007_1512_1_2822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 995) ec59007_1512_1_1162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2278 p c i (nat_lit 995) (ec59007_1512_1_2799 p c i)

private theorem ec59007_1512_1_2828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_495 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_572) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_572 (ec59007_1512_1_2014 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_495 p) ec59007_1512_1_1146 → @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1168 ec59007_1512_1_1146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_143 p) (ec59007_1512_1_495 p) ec59007_1512_1_1168 ec59007_1512_1_1146 (ec59007_1512_1_2820 p c i)

private theorem ec59007_1512_1_2844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_490 p) ec59007_1512_1_1316 → @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1174 ec59007_1512_1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_131 p) (ec59007_1512_1_490 p) ec59007_1512_1_1174 ec59007_1512_1_1316 (ec59007_1512_1_2822 p c i)

private theorem ec59007_1512_1_2854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_554 (ec59007_1512_1_1994 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_520 (ec59007_1512_1_1964 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1819 ec59007_1512_1_1840) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2668 p c i (ec59007_1512_1_2505 p c i)

private theorem ec59007_1512_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_483 (ec59007_1512_1_1943 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1976 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2020 ec59007_1512_1_1976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2020 ec59007_1512_1_1976 Bool.false Bool.false (ec59007_1512_1_2880 p c i)

private theorem ec59007_1512_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_471 (ec59007_1512_1_1916 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_448 (ec59007_1512_1_1860 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_414 (ec59007_1512_1_1830 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_347 (ec59007_1512_1_1707 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_347 (ec59007_1512_1_452 p c) (ec59007_1512_1_1707 p) (ec59007_1512_1_3003 p c i)

private theorem ec59007_1512_1_3069 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_325 (ec59007_1512_1_1481 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_325 (ec59007_1512_1_822 p) (ec59007_1512_1_1481 p) (ec59007_1512_1_3031 p c i)

private theorem ec59007_1512_1_3091 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_247 (ec59007_1512_1_1269 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_247 (ec59007_1512_1_533 p) (ec59007_1512_1_1269 p) (ec59007_1512_1_3069 p c i)

private theorem ec59007_1512_1_3120 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_157 (ec59007_1512_1_951 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_157 (ec59007_1512_1_574 p) (ec59007_1512_1_951 p) (ec59007_1512_1_3091 p c i)

private theorem ec59007_1512_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_107 (ec59007_1512_1_690 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_107 ec59007_1512_1_488 (ec59007_1512_1_690 p) (ec59007_1512_1_3120 p c i)

private theorem ec59007_1512_1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1339 ec59007_1512_1_1169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2548 p c i (ec59007_1512_1_2821 p c i)

private theorem ec59007_1512_1_3145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1339 ec59007_1512_1_1169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3144 p c i (ec59007_1512_1_388 p)

private theorem ec59007_1512_1_3163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_10) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311 (ec59007_1512_1_3139 p c i)

private theorem ec59007_1512_1_3172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1693) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1693 Bool.false (nat_lit 6553599) (ec59007_1512_1_3145 p c i)

private theorem ec59007_1512_1_3181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1174 ec59007_1512_1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2844 p c i (ec59007_1512_1_2563 p c i)

private theorem ec59007_1512_1_3182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1174 ec59007_1512_1_1316) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3181 p c i (ec59007_1512_1_387 p)

private theorem ec59007_1512_1_3204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1687) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1687 Bool.false (nat_lit 6553599) (ec59007_1512_1_3182 p c i)

private theorem ec59007_1512_1_3256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1403 ec59007_1512_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2265 p c i (ec59007_1512_1_214 p) (ec59007_1512_1_532 p) ec59007_1512_1_1403 ec59007_1512_1_928 (ec59007_1512_1_2281 p c i (nat_lit 6) (ec59007_1512_1_2379 p c i)) (ec59007_1512_1_3163 p c i)

private theorem ec59007_1512_1_3257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1403 ec59007_1512_1_928) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3256 p c i (ec59007_1512_1_426 p)

private theorem ec59007_1512_1_3278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1265 ec59007_1512_1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2666 p c i (ec59007_1512_1_2819 p c i)

private theorem ec59007_1512_1_3279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1265 ec59007_1512_1_1173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3278 p c i (ec59007_1512_1_390 p)

private theorem ec59007_1512_1_3285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1634) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1634 Bool.false (nat_lit 6553599) (ec59007_1512_1_3257 p c i)

private theorem ec59007_1512_1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1669) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1669 Bool.false (nat_lit 6553599) (ec59007_1512_1_3279 p c i)

private theorem ec59007_1512_1_3311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1698 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1645 ec59007_1512_1_1698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1645 ec59007_1512_1_1698 Bool.false Bool.false (ec59007_1512_1_3285 p c i)

private theorem ec59007_1512_1_3326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1709 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1676 ec59007_1512_1_1709) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1676 ec59007_1512_1_1709 Bool.false Bool.false (ec59007_1512_1_3301 p c i)

private theorem ec59007_1512_1_3362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1213 ec59007_1512_1_1176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2793 p c i (ec59007_1512_1_2774 p c i)

private theorem ec59007_1512_1_3363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1213 ec59007_1512_1_1176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3362 p c i (ec59007_1512_1_391 p)

private theorem ec59007_1512_1_3392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1642) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1642 Bool.false (nat_lit 6553599) (ec59007_1512_1_3363 p c i)

private theorem ec59007_1512_1_3483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1168 ec59007_1512_1_1146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2843 p c i (ec59007_1512_1_2828 p c i)

private theorem ec59007_1512_1_3484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1168 ec59007_1512_1_1146) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3483 p c i (ec59007_1512_1_389 p)

private theorem ec59007_1512_1_3501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1609) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1609 Bool.false (nat_lit 19660799) (ec59007_1512_1_3484 p c i)

private theorem ec59007_1512_1_3515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1651 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1618 ec59007_1512_1_1651) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1618 ec59007_1512_1_1651 Bool.false Bool.false (ec59007_1512_1_3501 p c i)

private theorem ec59007_1512_1_3784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1676 ec59007_1512_1_1709) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3326 p c i (ec59007_1512_1_3172 p c i)

private theorem ec59007_1512_1_3786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1645 ec59007_1512_1_1698) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3311 p c i (ec59007_1512_1_3204 p c i)

private theorem ec59007_1512_1_3863 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1618 ec59007_1512_1_1651) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3515 p c i (ec59007_1512_1_3392 p c i)

private theorem ec59007_1512_1_3872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1980 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1965 ec59007_1512_1_1980) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1965 ec59007_1512_1_1980 Bool.false Bool.false (ec59007_1512_1_3863 p c i)

private theorem ec59007_1512_1_3904 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2020 ec59007_1512_1_1976) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2923 p c i (ec59007_1512_1_3786 p c i)

private theorem ec59007_1512_1_3996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1965 ec59007_1512_1_1980) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3872 p c i (ec59007_1512_1_3784 p c i)

private theorem ec59007_1512_1_3998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2120 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2102 ec59007_1512_1_2120) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_2102 ec59007_1512_1_2120 Bool.false Bool.false (ec59007_1512_1_3996 p c i)

private theorem ec59007_1512_1_4037_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_2102 ec59007_1512_1_2120) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3998 p c i (ec59007_1512_1_3904 p c i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4037_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4037_q842_oai
