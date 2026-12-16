-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:35:18.524879+00:00
-- url     : https://prove2.me/submissions/2688f682-9b47-4133-ad91-d338fb8ddd03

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
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_38.hex_3b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_negM_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_fc.hex_ff.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEq_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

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

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_49 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).2

private theorem ec59007_1512_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).1

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).2

private theorem ec59007_1512_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_49 p).1

private theorem ec59007_1512_1_116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_63 p).2.2.1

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

private theorem ec59007_1512_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_91 p) ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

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

private theorem ec59007_1512_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_114 ((by decide +kernel))).2

private theorem ec59007_1512_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_91 p) → @LE.le Real Real.instLE (ec59007_1512_1_91 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_115 ((by decide +kernel))).2

private theorem ec59007_1512_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_102 ((by decide +kernel))).2

private theorem ec59007_1512_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_115)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_420 p).2.1

private theorem ec59007_1512_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_114)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_419 p).2.1

private theorem ec59007_1512_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_91 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_154 p ec59007_1512_1_96 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_421 p).2.1

private theorem ec59007_1512_1_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_502 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_502 p)

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).2

private theorem ec59007_1512_1_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_502 p))) (ec59007_1512_1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_509 p).2

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (And (@LT.lt Real Real.instLT (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_500 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (@LE.le Real Real.instLE (ec59007_1512_1_500 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec59007_1512_1_500 p)

private theorem ec59007_1512_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec59007_1512_1_500 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_500 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_527 p).1

private theorem ec59007_1512_1_575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_462 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1512_1_462 p) (ec59007_1512_1_65 p)

private theorem ec59007_1512_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_106 (ec59007_1512_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_50 p) (ec59007_1512_1_526 p)

private theorem ec59007_1512_1_1155 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_85 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_1062 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_1512_1_85 p) (ec59007_1512_1_1062 p) (ec59007_1512_1_116 p)

private theorem ec59007_1512_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_34 (ec59007_1512_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p)

private theorem ec59007_1512_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) (ec59007_1512_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) (ec59007_1512_1_523 p))) (ec59007_1512_1_800 p)

private theorem ec59007_1512_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_497 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (Nat.add ec59007_1512_1_395 ec59007_1512_1_476) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_497 p) (nat_lit 0) (ec59007_1512_1_121 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_720 p)) (ec59007_1512_1_726 p (nat_lit 1) (ec59007_1512_1_497 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_1377 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_720 p) ec59007_1512_1_395 ec59007_1512_1_476 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_720 p) ec59007_1512_1_287 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_720 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) (nat_lit 0) ec59007_1512_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_720 p)) (ec59007_1512_1_728 p ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p)) (ec59007_1512_1_1760 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_720 p) (ec59007_1512_1_138 p) (ec59007_1512_1_497 p) ec59007_1512_1_329 ec59007_1512_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_720 p) (ec59007_1512_1_59 p) ec59007_1512_1_230 (nat_lit 5) (ec59007_1512_1_726 p ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p))) (ec59007_1512_1_728 p (nat_lit 1) (ec59007_1512_1_497 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_1377 p)) (ec59007_1512_1_388 p)))

private theorem ec59007_1512_1_2310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) d_1 t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (d_1 : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1169407678713443044964184332221925294080) d_1), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1169407678713443044964184332221925294080) d_1) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1169407678713443044964184332221925294080) d_1 x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 d_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)

private theorem ec59007_1512_1_2316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_2311 p r c d i)

private theorem ec59007_1512_1_2342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_133 ec59007_1512_1_971 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133) (Nat.mul n ec59007_1512_1_971) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2318 p r c d i ec59007_1512_1_133 ec59007_1512_1_971

private theorem ec59007_1512_1_2344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_59 p) ec59007_1512_1_1236 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_59 p)) (Nat.mul n ec59007_1512_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2318 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1236

private theorem ec59007_1512_1_2345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) ec59007_1512_1_1246 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_59 p))) (Nat.mul n ec59007_1512_1_1246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2317 p r c d i (ec59007_1512_1_59 p) ec59007_1512_1_1246

private theorem ec59007_1512_1_2349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) ec59007_1512_1_1454 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_1512_1_163 p))) (Nat.mul n ec59007_1512_1_1454) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2317 p r c d i (ec59007_1512_1_163 p) ec59007_1512_1_1454

private theorem ec59007_1512_1_2383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_929 (ec59007_1512_1_2287 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_929 (ec59007_1512_1_163 p) (ec59007_1512_1_2287 p r c d i) (ec59007_1512_1_2310 p r c d i)

private theorem ec59007_1512_1_2384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_163 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_929) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_929 (ec59007_1512_1_163 p) (ec59007_1512_1_2287 p r c d i) (ec59007_1512_1_2310 p r c d i)

private theorem ec59007_1512_1_2392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_911 (ec59007_1512_1_2279 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_911 (ec59007_1512_1_531 p) (ec59007_1512_1_2279 p r c d i) (ec59007_1512_1_2383 p r c d i)

private theorem ec59007_1512_1_2403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_532 p) ec59007_1512_1_989 → @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1474 ec59007_1512_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_214 p) (ec59007_1512_1_532 p) ec59007_1512_1_1474 ec59007_1512_1_989 (ec59007_1512_1_2349 p r c d i (nat_lit 6) (ec59007_1512_1_2384 p r c d i))

private theorem ec59007_1512_1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_531 p) ec59007_1512_1_1452 → @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1470 ec59007_1512_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_263 p) (ec59007_1512_1_531 p) ec59007_1512_1_1470 ec59007_1512_1_1452 (ec59007_1512_1_2349 p r c d i (nat_lit 10000) (ec59007_1512_1_2384 p r c d i))

private theorem ec59007_1512_1_2437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_882 (ec59007_1512_1_2271 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_882 (ec59007_1512_1_155 p) (ec59007_1512_1_2271 p r c d i) (ec59007_1512_1_2392 p r c d i)

private theorem ec59007_1512_1_2438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_155 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_882) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_882 (ec59007_1512_1_155 p) (ec59007_1512_1_2271 p r c d i) (ec59007_1512_1_2392 p r c d i)

private theorem ec59007_1512_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_155 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_882) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_882 (ec59007_1512_1_155 p) (ec59007_1512_1_2271 p r c d i) (ec59007_1512_1_2392 p r c d i)

private theorem ec59007_1512_1_2467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_155 p)) (Nat.mul (nat_lit 3) ec59007_1512_1_1431) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2318 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1431 (nat_lit 3) (ec59007_1512_1_2438 p r c d i)

private theorem ec59007_1512_1_2468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_155 p))) (Nat.mul (nat_lit 300) ec59007_1512_1_1437) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2317 p r c d i (ec59007_1512_1_155 p) ec59007_1512_1_1437 (nat_lit 300) (ec59007_1512_1_2439 p r c d i)

private theorem ec59007_1512_1_2487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_529 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_876) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_876 (ec59007_1512_1_529 p) (ec59007_1512_1_2249 p r c d i) (ec59007_1512_1_2437 p r c d i)

private theorem ec59007_1512_1_2488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_876 (ec59007_1512_1_2249 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_876 (ec59007_1512_1_529 p) (ec59007_1512_1_2249 p r c d i) (ec59007_1512_1_2437 p r c d i)

private theorem ec59007_1512_1_2501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_529 p) ec59007_1512_1_1425 → @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1450 ec59007_1512_1_1425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_1450 ec59007_1512_1_1425 (ec59007_1512_1_2468 p r c d i)

private theorem ec59007_1512_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_531 p) (ec59007_1512_1_263 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1470 ec59007_1512_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2406 p r c d i (ec59007_1512_1_2313 p r c d i ec59007_1512_1_911 (ec59007_1512_1_531 p) (ec59007_1512_1_2279 p r c d i) (ec59007_1512_1_2383 p r c d i))

private theorem ec59007_1512_1_2523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1470 ec59007_1512_1_1452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2522 p r c d i (ec59007_1512_1_428 p)

private theorem ec59007_1512_1_2535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_847 (ec59007_1512_1_2226 p r c d i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_847 (ec59007_1512_1_83 p) (ec59007_1512_1_2226 p r c d i) (ec59007_1512_1_2488 p r c d i)

private theorem ec59007_1512_1_2554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 1584842932223999)) ec59007_1512_1_1862) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1862 Bool.false (nat_lit 1584842932223999) (ec59007_1512_1_2523 p r c d i)

private theorem ec59007_1512_1_2576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_810 (ec59007_1512_1_2198 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_810 (ec59007_1512_1_802 p r c d) (ec59007_1512_1_2198 p r c i) (ec59007_1512_1_2535 p r c d i)

private theorem ec59007_1512_1_2584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1720 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1867 ec59007_1512_1_1720) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1867 ec59007_1512_1_1720 Bool.false Bool.false (ec59007_1512_1_2554 p r c d i)

private theorem ec59007_1512_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_793) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_793 (ec59007_1512_1_497 p) (ec59007_1512_1_2189 p r c i) (ec59007_1512_1_2576 p r c d i)

private theorem ec59007_1512_1_2613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_497 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_793) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_793 (ec59007_1512_1_497 p) (ec59007_1512_1_2189 p r c i) (ec59007_1512_1_2576 p r c d i)

private theorem ec59007_1512_1_2614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_793 (ec59007_1512_1_2189 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_793 (ec59007_1512_1_497 p) (ec59007_1512_1_2189 p r c i) (ec59007_1512_1_2576 p r c d i)

private theorem ec59007_1512_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_138 p) ec59007_1512_1_1251 → @Eq Real (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1399 ec59007_1512_1_1251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2322 p r c d i (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) ec59007_1512_1_1399 ec59007_1512_1_1251 (ec59007_1512_1_2613 p r c d i)

private theorem ec59007_1512_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_490 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_779) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_779 (ec59007_1512_1_490 p) (ec59007_1512_1_2180 p r c i) (ec59007_1512_1_2614 p r c d i)

private theorem ec59007_1512_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_779 (ec59007_1512_1_2180 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_779 (ec59007_1512_1_490 p) (ec59007_1512_1_2180 p r c i) (ec59007_1512_1_2614 p r c d i)

private theorem ec59007_1512_1_2680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_161 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_771) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_771 (ec59007_1512_1_161 p) (ec59007_1512_1_2173 p r c i) (ec59007_1512_1_2647 p r c d i)

private theorem ec59007_1512_1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_771 (ec59007_1512_1_2173 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_771 (ec59007_1512_1_161 p) (ec59007_1512_1_2173 p r c i) (ec59007_1512_1_2647 p r c d i)

private theorem ec59007_1512_1_2688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_529 p) (ec59007_1512_1_220 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1450 ec59007_1512_1_1425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2501 p r c d i (ec59007_1512_1_2487 p r c d i)

private theorem ec59007_1512_1_2692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1450 ec59007_1512_1_1425) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2688 p r c d i (ec59007_1512_1_429 p)

private theorem ec59007_1512_1_2710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 65535)) ec59007_1512_1_1853) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1853 Bool.false (nat_lit 65535) (ec59007_1512_1_2692 p r c d i)

private theorem ec59007_1512_1_2716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_762 (ec59007_1512_1_2163 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_762 (ec59007_1512_1_627 p) (ec59007_1512_1_2163 p r c i) (ec59007_1512_1_2681 p r c d i)

private theorem ec59007_1512_1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_744 (ec59007_1512_1_2152 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_744 (ec59007_1512_1_484 p) (ec59007_1512_1_2152 p r c i) (ec59007_1512_1_2716 p r c d i)

private theorem ec59007_1512_1_2755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_484 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_744) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_744 (ec59007_1512_1_484 p) (ec59007_1512_1_2152 p r c i) (ec59007_1512_1_2716 p r c d i)

private theorem ec59007_1512_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_130 p) ec59007_1512_1_1254 → @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1349 ec59007_1512_1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2322 p r c d i (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) ec59007_1512_1_1349 ec59007_1512_1_1254 (ec59007_1512_1_2755 p r c d i)

private theorem ec59007_1512_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_734 (ec59007_1512_1_2146 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_734 (ec59007_1512_1_176 p) (ec59007_1512_1_2146 p r c i) (ec59007_1512_1_2753 p r c d i)

private theorem ec59007_1512_1_2816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_704 (ec59007_1512_1_2131 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_704 (ec59007_1512_1_946 p) (ec59007_1512_1_2131 p r c i) (ec59007_1512_1_2780 p r c d i)

private theorem ec59007_1512_1_2851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_684 (ec59007_1512_1_2106 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_684 (ec59007_1512_1_1076 p) (ec59007_1512_1_2106 p r c i) (ec59007_1512_1_2816 p r c d i)

private theorem ec59007_1512_1_2852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_1076 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_684) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_684 (ec59007_1512_1_1076 p) (ec59007_1512_1_2106 p r c i) (ec59007_1512_1_2816 p r c d i)

private theorem ec59007_1512_1_2881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_161 p) ec59007_1512_1_1379 → @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1313 ec59007_1512_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_1076 p) (ec59007_1512_1_161 p) ec59007_1512_1_1313 ec59007_1512_1_1379 (ec59007_1512_1_2852 p r c d i)

private theorem ec59007_1512_1_2895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_51 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_674) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_674 (ec59007_1512_1_51 p) (ec59007_1512_1_2094 p r c i) (ec59007_1512_1_2851 p r c d i)

private theorem ec59007_1512_1_2896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_51 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_674) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_674 (ec59007_1512_1_51 p) (ec59007_1512_1_2094 p r c i) (ec59007_1512_1_2851 p r c d i)

private theorem ec59007_1512_1_2897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_674 (ec59007_1512_1_2094 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_674 (ec59007_1512_1_51 p) (ec59007_1512_1_2094 p r c i) (ec59007_1512_1_2851 p r c d i)

private theorem ec59007_1512_1_2924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec59007_1512_1_51 p))) (Nat.mul (nat_lit 3) ec59007_1512_1_1281) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2317 p r c d i (ec59007_1512_1_51 p) ec59007_1512_1_1281 (nat_lit 3) (ec59007_1512_1_2895 p r c d i)

private theorem ec59007_1512_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_493 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_642) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_642 (ec59007_1512_1_493 p) (ec59007_1512_1_2087 p r c i) (ec59007_1512_1_2897 p r c d i)

private theorem ec59007_1512_1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_642 (ec59007_1512_1_2087 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_642 (ec59007_1512_1_493 p) (ec59007_1512_1_2087 p r c i) (ec59007_1512_1_2897 p r c d i)

private theorem ec59007_1512_1_2956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_493 p) ec59007_1512_1_1250 → @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1303 ec59007_1512_1_1250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_140 p) (ec59007_1512_1_493 p) ec59007_1512_1_1303 ec59007_1512_1_1250 (ec59007_1512_1_2924 p r c d i)

private theorem ec59007_1512_1_2973 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_629 (ec59007_1512_1_2079 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_629 (ec59007_1512_1_59 p) (ec59007_1512_1_2079 p r c i) (ec59007_1512_1_2936 p r c d i)

private theorem ec59007_1512_1_2975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_629 (ec59007_1512_1_59 p) (ec59007_1512_1_2079 p r c i) (ec59007_1512_1_2936 p r c d i)

private theorem ec59007_1512_1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_629 (ec59007_1512_1_59 p) (ec59007_1512_1_2079 p r c i) (ec59007_1512_1_2936 p r c d i)

private theorem ec59007_1512_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 995) ec59007_1512_1_1246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2345 p r c d i (nat_lit 995) (ec59007_1512_1_2975 p r c d i)

private theorem ec59007_1512_1_3006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 300) ec59007_1512_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2344 p r c d i (nat_lit 300) (ec59007_1512_1_2978 p r c d i)

private theorem ec59007_1512_1_3007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1512_1_59 p))) (Nat.mul (nat_lit 1000) ec59007_1512_1_1246) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2345 p r c d i (nat_lit 1000) (ec59007_1512_1_2975 p r c d i)

private theorem ec59007_1512_1_3008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec59007_1512_1_59 p)) (Nat.mul (nat_lit 5) ec59007_1512_1_1236) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2344 p r c d i (nat_lit 5) (ec59007_1512_1_2978 p r c d i)

private theorem ec59007_1512_1_3014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_495 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_604 (ec59007_1512_1_495 p) (ec59007_1512_1_2067 p r c i) (ec59007_1512_1_2973 p r c d i)

private theorem ec59007_1512_1_3015 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_604 (ec59007_1512_1_2067 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_604 (ec59007_1512_1_495 p) (ec59007_1512_1_2067 p r c i) (ec59007_1512_1_2973 p r c d i)

private theorem ec59007_1512_1_3016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_495 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_604) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_604 (ec59007_1512_1_495 p) (ec59007_1512_1_2067 p r c i) (ec59007_1512_1_2973 p r c d i)

private theorem ec59007_1512_1_3036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_495 p) ec59007_1512_1_1224 → @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1258 ec59007_1512_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_143 p) (ec59007_1512_1_495 p) ec59007_1512_1_1258 ec59007_1512_1_1224 (ec59007_1512_1_3007 p r c d i)

private theorem ec59007_1512_1_3037 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_490 p) ec59007_1512_1_1390 → @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1266 ec59007_1512_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_131 p) (ec59007_1512_1_490 p) ec59007_1512_1_1266 ec59007_1512_1_1390 (ec59007_1512_1_3005 p r c d i)

private theorem ec59007_1512_1_3053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_51 p) ec59007_1512_1_1294 → @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1231 ec59007_1512_1_1294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_495 p) (ec59007_1512_1_51 p) ec59007_1512_1_1231 ec59007_1512_1_1294 (ec59007_1512_1_3016 p r c d i)

private theorem ec59007_1512_1_3057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_586 (ec59007_1512_1_2056 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_586 (ec59007_1512_1_501 p) (ec59007_1512_1_2056 p r c i) (ec59007_1512_1_3015 p r c d i)

private theorem ec59007_1512_1_3058 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_501 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_586) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_586 (ec59007_1512_1_501 p) (ec59007_1512_1_2056 p r c i) (ec59007_1512_1_3015 p r c d i)

private theorem ec59007_1512_1_3089 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_543 p) ec59007_1512_1_1187 → @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1210 ec59007_1512_1_1187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) ec59007_1512_1_1210 ec59007_1512_1_1187 (ec59007_1512_1_3058 p r c d i)

private theorem ec59007_1512_1_3100 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_570 (ec59007_1512_1_2035 p r c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_570 (ec59007_1512_1_543 p) (ec59007_1512_1_2035 p r c i) (ec59007_1512_1_3057 p r c d i)

private theorem ec59007_1512_1_3101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_570) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_570 (ec59007_1512_1_543 p) (ec59007_1512_1_2035 p r c i) (ec59007_1512_1_3057 p r c d i)

private theorem ec59007_1512_1_3132 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_544 (ec59007_1512_1_2012 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_544 (ec59007_1512_1_99 p i) (ec59007_1512_1_2012 p r c) (ec59007_1512_1_3100 p r c d i)

private theorem ec59007_1512_1_3168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_502 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_512) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_512 (ec59007_1512_1_502 p) (ec59007_1512_1_1991 p r c) (ec59007_1512_1_3132 p r c d i)

private theorem ec59007_1512_1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_512 (ec59007_1512_1_1991 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_512 (ec59007_1512_1_502 p) (ec59007_1512_1_1991 p r c) (ec59007_1512_1_3132 p r c d i)

private theorem ec59007_1512_1_3196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_547 p) ec59007_1512_1_1153 → @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1166 ec59007_1512_1_1153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_502 p) (ec59007_1512_1_547 p) ec59007_1512_1_1166 ec59007_1512_1_1153 (ec59007_1512_1_3168 p r c d i)

private theorem ec59007_1512_1_3197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_487) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_487 (ec59007_1512_1_547 p) (ec59007_1512_1_1966 p r c) (ec59007_1512_1_3169 p r c d i)

private theorem ec59007_1512_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_487 (ec59007_1512_1_1966 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_487 (ec59007_1512_1_547 p) (ec59007_1512_1_1966 p r c) (ec59007_1512_1_3169 p r c d i)

private theorem ec59007_1512_1_3218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_200 r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_464) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_464 (ec59007_1512_1_200 r) (ec59007_1512_1_1944 p r c) (ec59007_1512_1_3198 p r c d i)

private theorem ec59007_1512_1_3219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_464 (ec59007_1512_1_1944 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_464 (ec59007_1512_1_200 r) (ec59007_1512_1_1944 p r c) (ec59007_1512_1_3198 p r c d i)

private theorem ec59007_1512_1_3240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_497 p) ec59007_1512_1_1396 → @LE.le Real Real.instLE (ec59007_1512_1_200 r) (ec59007_1512_1_497 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1134 ec59007_1512_1_1396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2319 p r c d i (ec59007_1512_1_200 r) (ec59007_1512_1_497 p) ec59007_1512_1_1134 ec59007_1512_1_1396 (ec59007_1512_1_3218 p r c d i)

private theorem ec59007_1512_1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_447 (ec59007_1512_1_1920 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_447 (ec59007_1512_1_479 r) (ec59007_1512_1_1920 p r c) (ec59007_1512_1_3219 p r c d i)

private theorem ec59007_1512_1_3277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_408 (ec59007_1512_1_1826 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_408 (ec59007_1512_1_822 p) (ec59007_1512_1_1826 p r c) (ec59007_1512_1_3245 p r c d i)

private theorem ec59007_1512_1_3304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_370 (ec59007_1512_1_1650 p r c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_370 (ec59007_1512_1_620 r c) (ec59007_1512_1_1650 p r c) (ec59007_1512_1_3277 p r c d i)

private theorem ec59007_1512_1_3329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_319 (ec59007_1512_1_1483 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_319 (ec59007_1512_1_721 p r c) (ec59007_1512_1_1483 p) (ec59007_1512_1_3304 p r c d i)

private theorem ec59007_1512_1_3348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_161 p) (ec59007_1512_1_1076 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1313 ec59007_1512_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2881 p r c d i (ec59007_1512_1_2680 p r c d i)

private theorem ec59007_1512_1_3350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1313 ec59007_1512_1_1379) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3348 p r c d i (ec59007_1512_1_1155 p)

private theorem ec59007_1512_1_3352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_533 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_219 (ec59007_1512_1_533 p) (ec59007_1512_1_1279 p) (ec59007_1512_1_3329 p r c d i)

private theorem ec59007_1512_1_3353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_219 (ec59007_1512_1_1279 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_219 (ec59007_1512_1_533 p) (ec59007_1512_1_1279 p) (ec59007_1512_1_3329 p r c d i)

private theorem ec59007_1512_1_3354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_219) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_219 (ec59007_1512_1_533 p) (ec59007_1512_1_1279 p) (ec59007_1512_1_3329 p r c d i)

private theorem ec59007_1512_1_3383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1786) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1786 Bool.false (nat_lit 6553599) (ec59007_1512_1_3350 p r c d i)

private theorem ec59007_1512_1_3384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_574 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_162) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_162 (ec59007_1512_1_574 p) (ec59007_1512_1_953 p) (ec59007_1512_1_3353 p r c d i)

private theorem ec59007_1512_1_3385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_162 (ec59007_1512_1_953 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_162 (ec59007_1512_1_574 p) (ec59007_1512_1_953 p) (ec59007_1512_1_3353 p r c d i)

private theorem ec59007_1512_1_3386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_533 p))) ec59007_1512_1_1050 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_533 p) ec59007_1512_1_1050 (ec59007_1512_1_3352 p r c d i)

private theorem ec59007_1512_1_3388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_223 p) ec59007_1512_1_1448 → @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1047 ec59007_1512_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2322 p r c d i (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) ec59007_1512_1_1047 ec59007_1512_1_1448 (ec59007_1512_1_3354 p r c d i)

private theorem ec59007_1512_1_3393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_497 p) (ec59007_1512_1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1399 ec59007_1512_1_1251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2633 p r c d i (ec59007_1512_1_3008 p r c d i)

private theorem ec59007_1512_1_3394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1399 ec59007_1512_1_1251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3393 p r c d i (ec59007_1512_1_388 p)

private theorem ec59007_1512_1_3408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_942 ec59007_1512_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2314 p r c d i ec59007_1512_1_112 ec59007_1512_1_488 (ec59007_1512_1_698 p) (ec59007_1512_1_3385 p r c d i)

private theorem ec59007_1512_1_3409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_112 (ec59007_1512_1_698 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_112 ec59007_1512_1_488 (ec59007_1512_1_698 p) (ec59007_1512_1_3385 p r c d i)

private theorem ec59007_1512_1_3410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (ec59007_1512_1_574 p) ec59007_1512_1_1034 → @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1050 ec59007_1512_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2324 p r c d i (ec59007_1512_1_540 p) (ec59007_1512_1_574 p) ec59007_1512_1_1050 ec59007_1512_1_1034 (ec59007_1512_1_3386 p r c d i)

private theorem ec59007_1512_1_3413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1611 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1796 ec59007_1512_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1796 ec59007_1512_1_1611 Bool.false Bool.false (ec59007_1512_1_3383 p r c d i)

private theorem ec59007_1512_1_3418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1787) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1787 Bool.false (nat_lit 6553599) (ec59007_1512_1_3394 p r c d i)

private theorem ec59007_1512_1_3433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i) ec59007_1512_1_35 ec59007_1512_1_320 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2312 p r c d i ec59007_1512_1_35 (ec59007_1512_1_532 p) ec59007_1512_1_320 (ec59007_1512_1_3409 p r c d i)

private theorem ec59007_1512_1_3435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) (ec59007_1512_1_532 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 ec59007_1512_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i ec59007_1512_1_35 (ec59007_1512_1_532 p) ec59007_1512_1_320 (ec59007_1512_1_3409 p r c d i)

private theorem ec59007_1512_1_3437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1512_1_488)) (Nat.mul (nat_lit 100) ec59007_1512_1_1001) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2317 p r c d i ec59007_1512_1_488 ec59007_1512_1_1001 (nat_lit 100) (ec59007_1512_1_3408 p r c d i)

private theorem ec59007_1512_1_3441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_490 p) (ec59007_1512_1_131 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1266 ec59007_1512_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3037 p r c d i (ec59007_1512_1_2645 p r c d i)

private theorem ec59007_1512_1_3442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1266 ec59007_1512_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3441 p r c d i (ec59007_1512_1_387 p)

private theorem ec59007_1512_1_3453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1798 ec59007_1512_1_1857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1798 ec59007_1512_1_1857 Bool.false Bool.false (ec59007_1512_1_3418 p r c d i)

private theorem ec59007_1512_1_3460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221925294080) ec59007_1512_1_942 (ec59007_1512_1_2291 p r c d i)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_942 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2313 p r c d i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221925294080)) (ec59007_1512_1_3433 p r c d i)

private theorem ec59007_1512_1_3462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_186 ec59007_1512_1_988 → @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1027 ec59007_1512_1_988) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2316 p r c d i ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_1027 ec59007_1512_1_988 (ec59007_1512_1_3437 p r c d i)

private theorem ec59007_1512_1_3470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1779) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1779 Bool.false (nat_lit 6553599) (ec59007_1512_1_3442 p r c d i)

private theorem ec59007_1512_1_3487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2311 p r c d i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec59007_1512_1_133) (Nat.mul (nat_lit 70) ec59007_1512_1_971) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2342 p r c d i (nat_lit 70) (ec59007_1512_1_3460 p r c d i)

private theorem ec59007_1512_1_3497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1957 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1788 ec59007_1512_1_1957) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1788 ec59007_1512_1_1957 Bool.false Bool.false (ec59007_1512_1_3470 p r c d i)

private theorem ec59007_1512_1_3505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_971) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2316 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_971 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_2311 p r c d i)) (ec59007_1512_1_3460 p r c d i)

private theorem ec59007_1512_1_3506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add (nat_lit 0) ec59007_1512_1_971) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3505 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1512_1_3518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 292351919678360761193473852684023758847)) ec59007_1512_1_977) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_977 Bool.true (nat_lit 292351919678360761193473852684023758847) (ec59007_1512_1_3506 p r c d i)

private theorem ec59007_1512_1_3540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_484 p) (ec59007_1512_1_130 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1349 ec59007_1512_1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2772 p r c d i (ec59007_1512_1_3006 p r c d i)

private theorem ec59007_1512_1_3541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1349 ec59007_1512_1_1254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3540 p r c d i (ec59007_1512_1_390 p)

private theorem ec59007_1512_1_3542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_532 p) (ec59007_1512_1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1474 ec59007_1512_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2403 p r c d i (ec59007_1512_1_3435 p r c d i)

private theorem ec59007_1512_1_3543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1474 ec59007_1512_1_989) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3542 p r c d i (ec59007_1512_1_426 p)

private theorem ec59007_1512_1_3557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_533 p) (ec59007_1512_1_223 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1047 ec59007_1512_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3388 p r c d i (ec59007_1512_1_2467 p r c d i)

private theorem ec59007_1512_1_3558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1047 ec59007_1512_1_1448) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3557 p r c d i (ec59007_1512_1_427 p)

private theorem ec59007_1512_1_3564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1753) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1753 Bool.false (nat_lit 6553599) (ec59007_1512_1_3541 p r c d i)

private theorem ec59007_1512_1_3566 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1702) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1702 Bool.false (nat_lit 6553599) (ec59007_1512_1_3543 p r c d i)

private theorem ec59007_1512_1_3569 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_200 r) (ec59007_1512_1_497 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1134 ec59007_1512_1_1396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3240 p r c d i (ec59007_1512_1_2612 p r c d i)

private theorem ec59007_1512_1_3581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1713) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1713 Bool.false (nat_lit 6553599) (ec59007_1512_1_3558 p r c d i)

private theorem ec59007_1512_1_3582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1134 ec59007_1512_1_1396) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3569 p r c d i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec59007_1512_1_139 r) (ec59007_1512_1_473 p) hr (Real.log_natCast_nonneg r) (ec59007_1512_1_2187 p))

private theorem ec59007_1512_1_3598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1718) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1718 Bool.false (nat_lit 6553599) (ec59007_1512_1_3582 p r c d hr i)

private theorem ec59007_1512_1_3607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1014 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1730 ec59007_1512_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1730 ec59007_1512_1_1014 Bool.false Bool.true (ec59007_1512_1_3598 p r c d hr i)

private theorem ec59007_1512_1_3611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_493 p) (ec59007_1512_1_140 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1303 ec59007_1512_1_1250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2956 p r c d i (ec59007_1512_1_2934 p r c d i)

private theorem ec59007_1512_1_3613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1303 ec59007_1512_1_1250) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3611 p r c d i (ec59007_1512_1_391 p)

private theorem ec59007_1512_1_3621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1726) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1726 Bool.false (nat_lit 6553599) (ec59007_1512_1_3613 p r c d i)

private theorem ec59007_1512_1_3628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_51 p) (ec59007_1512_1_495 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1231 ec59007_1512_1_1294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3053 p r c d i (ec59007_1512_1_2896 p r c d i)

private theorem ec59007_1512_1_3629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1231 ec59007_1512_1_1294) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3628 p r c d i (ec59007_1512_1_575 p)

private theorem ec59007_1512_1_3638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1768 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1741 ec59007_1512_1_1768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1741 ec59007_1512_1_1768 Bool.false Bool.false (ec59007_1512_1_3621 p r c d i)

private theorem ec59007_1512_1_3642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1696) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1696 Bool.false (nat_lit 19660799) (ec59007_1512_1_3629 p r c d i)

private theorem ec59007_1512_1_3668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_495 p) (ec59007_1512_1_143 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1258 ec59007_1512_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3036 p r c d i (ec59007_1512_1_3014 p r c d i)

private theorem ec59007_1512_1_3669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1258 ec59007_1512_1_1224) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3668 p r c d i (ec59007_1512_1_389 p)

private theorem ec59007_1512_1_3677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 19660799)) ec59007_1512_1_1686) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1686 Bool.false (nat_lit 19660799) (ec59007_1512_1_3669 p r c d i)

private theorem ec59007_1512_1_3704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1867 ec59007_1512_1_1720) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2584 p r c d i (ec59007_1512_1_3566 p r c d i)

private theorem ec59007_1512_1_3711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1210 ec59007_1512_1_1187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3089 p r c d i (ec59007_1512_1_3101 p r c d i)

private theorem ec59007_1512_1_3712 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1210 ec59007_1512_1_1187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3711 p r c d i (ec59007_1512_1_523 p)

private theorem ec59007_1512_1_3716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1798 ec59007_1512_1_1857) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3453 p r c d i (ec59007_1512_1_2710 p r c d i)

private theorem ec59007_1512_1_3720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2064 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2016 ec59007_1512_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_2016 ec59007_1512_1_2064 Bool.false Bool.false (ec59007_1512_1_3704 p r c d i)

private theorem ec59007_1512_1_3721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 24182783999)) ec59007_1512_1_1646) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1646 Bool.false (nat_lit 24182783999) (ec59007_1512_1_3712 p r c d i)

private theorem ec59007_1512_1_3732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1699 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1659 ec59007_1512_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1659 ec59007_1512_1_1699 Bool.false Bool.false (ec59007_1512_1_3721 p r c d i)

private theorem ec59007_1512_1_3759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_547 p) (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1166 ec59007_1512_1_1153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3196 p r c d i (ec59007_1512_1_3197 p r c d i)

private theorem ec59007_1512_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1166 ec59007_1512_1_1153) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3759 p r c d i (ec59007_1512_1_525 p)

private theorem ec59007_1512_1_3767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 15848429322279321599)) ec59007_1512_1_1600) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1600 Bool.false (nat_lit 15848429322279321599) (ec59007_1512_1_3760 p r c d i)

private theorem ec59007_1512_1_3834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @Eq Real (ec59007_1512_1_574 p) (ec59007_1512_1_540 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1050 ec59007_1512_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3410 p r c d i (ec59007_1512_1_3384 p r c d i)

private theorem ec59007_1512_1_3835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1050 ec59007_1512_1_1034) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3834 p r c d i (ec59007_1512_1_534 p)

private theorem ec59007_1512_1_3842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1520) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1520 Bool.false (nat_lit 6553599) (ec59007_1512_1_3835 p r c d i)

private theorem ec59007_1512_1_3847 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1733 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1525 ec59007_1512_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1525 ec59007_1512_1_1733 Bool.false Bool.false (ec59007_1512_1_3842 p r c d i)

private theorem ec59007_1512_1_3869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_519 ec59007_1512_1_186 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1027 ec59007_1512_1_988) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3462 p r c d i (ec59007_1512_1_3487 p r c d i)

private theorem ec59007_1512_1_3870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1027 ec59007_1512_1_988) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3869 p r c d i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec59007_1512_1_3874 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.mul (Nat.succ (nat_lit 196607)) ec59007_1512_1_1497) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2323 p r c d i ec59007_1512_1_1497 Bool.true (nat_lit 196607) (ec59007_1512_1_3870 p r c d i)

private theorem ec59007_1512_1_3880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1708 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1513 ec59007_1512_1_1708) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1513 ec59007_1512_1_1708 Bool.true Bool.false (ec59007_1512_1_3874 p r c d i)

private theorem ec59007_1512_1_3905 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1730 ec59007_1512_1_1014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3607 p r c d hr i (ec59007_1512_1_3518 p r c d i)

private theorem ec59007_1512_1_3910 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1953 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1889 ec59007_1512_1_1953) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1889 ec59007_1512_1_1953 Bool.true Bool.true (ec59007_1512_1_3905 p r c d hr i)

private theorem ec59007_1512_1_3916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1741 ec59007_1512_1_1768) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3638 p r c d i (ec59007_1512_1_3564 p r c d i)

private theorem ec59007_1512_1_3919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2024 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1997 ec59007_1512_1_2024) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1997 ec59007_1512_1_2024 Bool.false Bool.false (ec59007_1512_1_3916 p r c d i)

private theorem ec59007_1512_1_3930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1796 ec59007_1512_1_1611) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3413 p r c d i (ec59007_1512_1_3767 p r c d i)

private theorem ec59007_1512_1_3931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_1979 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1981 ec59007_1512_1_1979) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_1981 ec59007_1512_1_1979 Bool.false Bool.false (ec59007_1512_1_3930 p r c d i)

private theorem ec59007_1512_1_3946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1659 ec59007_1512_1_1699) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3732 p r c d i (ec59007_1512_1_3677 p r c d i)

private theorem ec59007_1512_1_3983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1525 ec59007_1512_1_1733) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3847 p r c d i (ec59007_1512_1_3581 p r c d i)

private theorem ec59007_1512_1_3993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1513 ec59007_1512_1_1708) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3880 p r c d i (ec59007_1512_1_3642 p r c d i)

private theorem ec59007_1512_1_3999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1997 ec59007_1512_1_2024) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3919 p r c d i (ec59007_1512_1_3716 p r c d i)

private theorem ec59007_1512_1_4000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2150 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2128 ec59007_1512_1_2150) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_2128 ec59007_1512_1_2150 Bool.false Bool.false (ec59007_1512_1_3999 p r c d i)

private theorem ec59007_1512_1_4006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1788 ec59007_1512_1_1957) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3497 p r c d i (ec59007_1512_1_3983 p r c d i)

private theorem ec59007_1512_1_4021 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1981 ec59007_1512_1_1979) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3931 p r c d i (ec59007_1512_1_3946 p r c d i)

private theorem ec59007_1512_1_4025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2016 ec59007_1512_1_2064) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3720 p r c d i (ec59007_1512_1_4006 p r c d i)

private theorem ec59007_1512_1_4029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_1889 ec59007_1512_1_1953) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3910 p r c d hr i (ec59007_1512_1_3993 p r c d i)

private theorem ec59007_1512_1_4031 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2107 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2074 ec59007_1512_1_2107) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_2074 ec59007_1512_1_2107 Bool.true Bool.false (ec59007_1512_1_4029 p r c d hr i)

private theorem ec59007_1512_1_4052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2128 ec59007_1512_1_2150) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4000 p r c d i (ec59007_1512_1_4025 p r c d i)

private theorem ec59007_1512_1_4060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2074 ec59007_1512_1_2107) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4031 p r c d hr i (ec59007_1512_1_4021 p r c d i)

private theorem ec59007_1512_1_4061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2293 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2214 ec59007_1512_1_2293) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_2214 ec59007_1512_1_2293 Bool.true Bool.false (ec59007_1512_1_4060 p r c d hr i)

private theorem ec59007_1512_1_4074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2214 ec59007_1512_1_2293) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_4061 p r c d hr i (ec59007_1512_1_4052 p r c d i)

private theorem ec59007_1512_1_4076_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) ec59007_1512_1_2371 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2311 p r c d i) (Nat.add ec59007_1512_1_2363 ec59007_1512_1_2371) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r c d : Nat) (hr : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast r)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2321 p r c d i ec59007_1512_1_2363 ec59007_1512_1_2371 Bool.true Bool.true (ec59007_1512_1_4074 p r c d hr i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_4076_q842_oai
