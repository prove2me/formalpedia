-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4074_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:56:02.063032+00:00
-- url     : https://prove2.me/submissions/6b95f6b5-85d4-40a1-9501-068cd6e83de0

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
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
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_NetworkConstruction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

namespace Plan

noncomputable section

variable {p : Params} (r : Plan p) {P : PacketSys (G p.s ℤ)} (b : Pad p P r.pad)

private theorem ec41470_3400_1g1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1g1_51 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3400_1g1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).2

private theorem ec41470_3400_1g1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_7 p).1

private theorem ec41470_3400_1g1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1g1_59 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_52 p).2

private theorem ec41470_3400_1g1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_46 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_46 p r))) (ec41470_3400_1g1_46 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_46 p r)

private theorem ec41470_3400_1g1_68 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_51 p r).2

private theorem ec41470_3400_1g1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_46 p r))) (ec41470_3400_1g1_46 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_64 p r).2

private theorem ec41470_3400_1g1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_2 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_2 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_2 p)

private theorem ec41470_3400_1g1_93 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_59 p).2.2

private theorem ec41470_3400_1g1_110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).2

private theorem ec41470_3400_1g1_111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1g1_68 p r).2.2.2

private theorem ec41470_3400_1g1_112 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_93 p).1

private theorem ec41470_3400_1g1_113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_2 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_76 p).1

private theorem ec41470_3400_1g1_133 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_110 p).1

private theorem ec41470_3400_1g1_143 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1g1_124 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_124 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_124

private theorem ec41470_3400_1g1_150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_81 p)

private theorem ec41470_3400_1g1_167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_77 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_77 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1g1_77 p)

private theorem ec41470_3400_1g1_191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1g1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1g1_108

private theorem ec41470_3400_1g1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_89 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_55 p ec41470_3400_1g1_83 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_89 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_298 p).2.1

private theorem ec41470_3400_1g1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_300 p).2.1

private theorem ec41470_3400_1g1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_105 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_81 p) → @LE.le Real Real.instLE (ec41470_3400_1g1_81 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_150 p ec41470_3400_1g1_82 ((by decide +kernel))).2

private theorem ec41470_3400_1g1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_2 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_2 p) (ec41470_3400_1g1_81 p) (ec41470_3400_1g1_133 p)

private theorem ec41470_3400_1g1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_105)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_356 p).2.1

private theorem ec41470_3400_1g1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_81 p) ec41470_3400_1g1_82)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_82 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_81 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_358 p).2.1

private theorem ec41470_3400_1g1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1g1_77 p) ec41470_3400_1g1_73)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1g1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_77 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_167 p ec41470_3400_1g1_73 ((by decide +kernel))).2.2.1

private theorem ec41470_3400_1g1_406 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1g1_382 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_382 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1g1_382

private theorem ec41470_3400_1g1_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_432 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_432 p)

private theorem ec41470_3400_1g1_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1g1_434 p)

private theorem ec41470_3400_1g1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_434 p))) (ec41470_3400_1g1_434 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).2

private theorem ec41470_3400_1g1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1g1_432 p))) (ec41470_3400_1g1_432 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_449 p).2

private theorem ec41470_3400_1g1_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1g1_434 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_453 p).1

private theorem ec41470_3400_1g1_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_433 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_433 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_433 p)

private theorem ec41470_3400_1g1_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_433 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_433 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_458 p).1

private theorem ec41470_3400_1g1_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_13 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1g1_402 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1g1_13 p) (ec41470_3400_1g1_402 p) (ec41470_3400_1g1_110 p).2.1

private theorem ec41470_3400_1g1_580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1g1_557 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (@LE.le Real Real.instLE (ec41470_3400_1g1_557 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1g1_557 p)

private theorem ec41470_3400_1g1_581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1g1_557 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_557 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_580 p).1

private theorem ec41470_3400_1g1_678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1g1_122 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1g1_143 (ec41470_3400_1g1_122 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1g1_685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1g1_382 (ec41470_3400_1g1_430 p)) (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec41470_3400_1g1_406 (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

private theorem ec41470_3400_1g1_720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_440 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1g1_457 p) (ec41470_3400_1g1_53 p)

private theorem ec41470_3400_1g1_721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_435 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_435 p) (ec41470_3400_1g1_191 p)

private theorem ec41470_3400_1g1_777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_140 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_431 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_140 p) (ec41470_3400_1g1_431 p) (ec41470_3400_1g1_532 p)

private theorem ec41470_3400_1g1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1g1_89) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1g1_298 p).1 (ec41470_3400_1g1_720 p)

private theorem ec41470_3400_1g1_840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_385 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_122 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_385 p) (ec41470_3400_1g1_122 p) (ec41470_3400_1g1_678 p)

private theorem ec41470_3400_1g1_930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_870 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1g1_80 p) (ec41470_3400_1g1_870 p) (ec41470_3400_1g1_112 p)

private theorem ec41470_3400_1g1_982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_29 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1g1_397 p) (ec41470_3400_1g1_29 p r) (ec41470_3400_1g1_811 p) (ec41470_3400_1g1_111 p r).1

private theorem ec41470_3400_1g1_1301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_29 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1g1_669 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1g1_29 p r) (ec41470_3400_1g1_669 p) (ec41470_3400_1g1_111 p r).2 (ec41470_3400_1g1_982 p r)

private theorem ec41470_3400_1g1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1942344955693695750710223629815464132684800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1942344955693695750710223629815464132684800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1942344955693695750710223629815464132684800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)

private theorem ec41470_3400_1g1_2243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1g1_2238 p r)

private theorem ec41470_3400_1g1_2254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_124 ec41470_3400_1g1_963 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1g1_124) (Nat.mul n ec41470_3400_1g1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r ec41470_3400_1g1_124 ec41470_3400_1g1_963

private theorem ec41470_3400_1g1_2306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_924 (ec41470_3400_1g1_2216 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_924 (ec41470_3400_1g1_376 p r) (ec41470_3400_1g1_2216 p r) (ec41470_3400_1g1_2241 p r)

private theorem ec41470_3400_1g1_2406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_917 (ec41470_3400_1g1_2209 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_917 (ec41470_3400_1g1_513 p r) (ec41470_3400_1g1_2209 p r) (ec41470_3400_1g1_2306 p r)

private theorem ec41470_3400_1g1_2410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2285 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2294 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2285 ec41470_3400_1g1_2294) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2285 ec41470_3400_1g1_2294

private theorem ec41470_3400_1g1_2412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2294 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2285 ec41470_3400_1g1_2294) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2410 p r Bool.true

private theorem ec41470_3400_1g1_2413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2294 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2285 ec41470_3400_1g1_2294) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2412 p r Bool.true

private theorem ec41470_3400_1g1_2443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_902 (ec41470_3400_1g1_2174 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_902 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2174 p r) (ec41470_3400_1g1_2406 p r)

private theorem ec41470_3400_1g1_2445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_427 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_902) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_902 (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_2174 p r) (ec41470_3400_1g1_2406 p r)

private theorem ec41470_3400_1g1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_136 p) ec41470_3400_1g1_1337 → @Eq Real (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_136 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1412 ec41470_3400_1g1_1337) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_136 p) ec41470_3400_1g1_1412 ec41470_3400_1g1_1337 (ec41470_3400_1g1_2445 p r)

private theorem ec41470_3400_1g1_2472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_897 (ec41470_3400_1g1_2161 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_897 (ec41470_3400_1g1_1184 p) (ec41470_3400_1g1_2161 p r) (ec41470_3400_1g1_2443 p r)

private theorem ec41470_3400_1g1_2496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_684 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_886) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_886 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2155 p r) (ec41470_3400_1g1_2472 p r)

private theorem ec41470_3400_1g1_2497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_886 (ec41470_3400_1g1_2155 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_886 (ec41470_3400_1g1_684 p) (ec41470_3400_1g1_2155 p r) (ec41470_3400_1g1_2472 p r)

private theorem ec41470_3400_1g1_2512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_149 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_877) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_877 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2149 p r) (ec41470_3400_1g1_2497 p r)

private theorem ec41470_3400_1g1_2513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_877 (ec41470_3400_1g1_2149 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_877 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2149 p r) (ec41470_3400_1g1_2497 p r)

private theorem ec41470_3400_1g1_2514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_149 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_877) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_877 (ec41470_3400_1g1_149 p) (ec41470_3400_1g1_2149 p r) (ec41470_3400_1g1_2497 p r)

private theorem ec41470_3400_1g1_2523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3400_1g1_149 p))) (Nat.mul (nat_lit 214) ec41470_3400_1g1_1393) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1393 (nat_lit 214) (ec41470_3400_1g1_2512 p r)

private theorem ec41470_3400_1g1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1g1_149 p)) (Nat.mul (nat_lit 3) ec41470_3400_1g1_1395) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1395 (nat_lit 3) (ec41470_3400_1g1_2514 p r)

private theorem ec41470_3400_1g1_2531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_868 (ec41470_3400_1g1_2142 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_868 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2142 p r) (ec41470_3400_1g1_2513 p r)

private theorem ec41470_3400_1g1_2533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_460 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_868 (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_2142 p r) (ec41470_3400_1g1_2513 p r)

private theorem ec41470_3400_1g1_2542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_460 p) ec41470_3400_1g1_1382 → @Eq Real (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1402 ec41470_3400_1g1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_202 p) (ec41470_3400_1g1_460 p) ec41470_3400_1g1_1402 ec41470_3400_1g1_1382 (ec41470_3400_1g1_2523 p r)

private theorem ec41470_3400_1g1_2559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_461 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_853) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_853 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2136 p r) (ec41470_3400_1g1_2531 p r)

private theorem ec41470_3400_1g1_2560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_853 (ec41470_3400_1g1_2136 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_853 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2136 p r) (ec41470_3400_1g1_2531 p r)

private theorem ec41470_3400_1g1_2561 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_461 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_853) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_853 (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_2136 p r) (ec41470_3400_1g1_2531 p r)

private theorem ec41470_3400_1g1_2571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1080 → @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1377 ec41470_3400_1g1_1080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) ec41470_3400_1g1_1377 ec41470_3400_1g1_1080 (ec41470_3400_1g1_2559 p r)

private theorem ec41470_3400_1g1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_838 (ec41470_3400_1g1_2132 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_838 (ec41470_3400_1g1_166 p) (ec41470_3400_1g1_2132 p r) (ec41470_3400_1g1_2560 p r)

private theorem ec41470_3400_1g1_2602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_832 (ec41470_3400_1g1_2125 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_832 (ec41470_3400_1g1_818 p) (ec41470_3400_1g1_2125 p r) (ec41470_3400_1g1_2582 p r)

private theorem ec41470_3400_1g1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_822 (ec41470_3400_1g1_2117 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_822 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2117 p r) (ec41470_3400_1g1_2602 p r)

private theorem ec41470_3400_1g1_2622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_883 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_822) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_822 (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_2117 p r) (ec41470_3400_1g1_2602 p r)

private theorem ec41470_3400_1g1_2635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1229 → @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1353 ec41470_3400_1g1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_883 p) (ec41470_3400_1g1_162 p) ec41470_3400_1g1_1353 ec41470_3400_1g1_1229 (ec41470_3400_1g1_2622 p r)

private theorem ec41470_3400_1g1_2637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_815 (ec41470_3400_1g1_2110 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_815 (ec41470_3400_1g1_743 p) (ec41470_3400_1g1_2110 p r) (ec41470_3400_1g1_2620 p r)

private theorem ec41470_3400_1g1_2659 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_63 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_806) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_806 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2107 p r) (ec41470_3400_1g1_2637 p r)

private theorem ec41470_3400_1g1_2660 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_63 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_806) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_806 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2107 p r) (ec41470_3400_1g1_2637 p r)

private theorem ec41470_3400_1g1_2661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_806 (ec41470_3400_1g1_2107 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_806 (ec41470_3400_1g1_63 p) (ec41470_3400_1g1_2107 p r) (ec41470_3400_1g1_2637 p r)

private theorem ec41470_3400_1g1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_3400_1g1_63 p)) (Nat.mul (nat_lit 100) ec41470_3400_1g1_1330) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2248 p r (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1330 (nat_lit 100) (ec41470_3400_1g1_2659 p r)

private theorem ec41470_3400_1g1_2672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec41470_3400_1g1_63 p))) (Nat.mul (nat_lit 995) ec41470_3400_1g1_1324) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_63 p) ec41470_3400_1g1_1324 (nat_lit 995) (ec41470_3400_1g1_2660 p r)

private theorem ec41470_3400_1g1_2685 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_434 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_787) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_787 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2099 p r) (ec41470_3400_1g1_2661 p r)

private theorem ec41470_3400_1g1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_787 (ec41470_3400_1g1_2099 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_787 (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_2099 p r) (ec41470_3400_1g1_2661 p r)

private theorem ec41470_3400_1g1_2693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1234 → @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1340 ec41470_3400_1g1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_121 p) (ec41470_3400_1g1_417 p) ec41470_3400_1g1_1340 ec41470_3400_1g1_1234 (ec41470_3400_1g1_2672 p r)

private theorem ec41470_3400_1g1_2700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1297 → @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1309 ec41470_3400_1g1_1297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_434 p) (ec41470_3400_1g1_473 p) ec41470_3400_1g1_1309 ec41470_3400_1g1_1297 (ec41470_3400_1g1_2685 p r)

private theorem ec41470_3400_1g1_2709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_778) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_778 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2088 p r) (ec41470_3400_1g1_2687 p r)

private theorem ec41470_3400_1g1_2711 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_778 (ec41470_3400_1g1_2088 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_778 (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_2088 p r) (ec41470_3400_1g1_2687 p r)

private theorem ec41470_3400_1g1_2728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_774 (ec41470_3400_1g1_2079 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_774 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2079 p r) (ec41470_3400_1g1_2711 p r)

private theorem ec41470_3400_1g1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_774 (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_2079 p r) (ec41470_3400_1g1_2711 p r)

private theorem ec41470_3400_1g1_2731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_460 p) (ec41470_3400_1g1_202 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1402 ec41470_3400_1g1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2542 p r (ec41470_3400_1g1_2533 p r)

private theorem ec41470_3400_1g1_2732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1402 ec41470_3400_1g1_1382) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2731 p r (ec41470_3400_1g1_361 p)

private theorem ec41470_3400_1g1_2747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1269 → @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1285 ec41470_3400_1g1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_432 p) (ec41470_3400_1g1_480 p) ec41470_3400_1g1_1285 ec41470_3400_1g1_1269 (ec41470_3400_1g1_2730 p r)

private theorem ec41470_3400_1g1_2748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 838860799)) ec41470_3400_1g1_1757) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1757 Bool.false (nat_lit 838860799) (ec41470_3400_1g1_2732 p r)

private theorem ec41470_3400_1g1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_754) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_754 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2077 p r) (ec41470_3400_1g1_2728 p r)

private theorem ec41470_3400_1g1_2753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_754 (ec41470_3400_1g1_2077 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_754 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2077 p r) (ec41470_3400_1g1_2728 p r)

private theorem ec41470_3400_1g1_2754 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_99 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_754) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_754 (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_2077 p r) (ec41470_3400_1g1_2728 p r)

private theorem ec41470_3400_1g1_2766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_99 p))) ec41470_3400_1g1_1279 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2246 p r (ec41470_3400_1g1_99 p) ec41470_3400_1g1_1279 (ec41470_3400_1g1_2754 p r)

private theorem ec41470_3400_1g1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1395 → @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1277 ec41470_3400_1g1_1395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) ec41470_3400_1g1_1277 ec41470_3400_1g1_1395 (ec41470_3400_1g1_2752 p r)

private theorem ec41470_3400_1g1_2771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_732) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_732 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2069 p r) (ec41470_3400_1g1_2753 p r)

private theorem ec41470_3400_1g1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_732 (ec41470_3400_1g1_2069 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_732 (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_2069 p r) (ec41470_3400_1g1_2753 p r)

private theorem ec41470_3400_1g1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1246 → @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1279 ec41470_3400_1g1_1246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_138 p) (ec41470_3400_1g1_180 p) ec41470_3400_1g1_1279 ec41470_3400_1g1_1246 (ec41470_3400_1g1_2766 p r)

private theorem ec41470_3400_1g1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_717 (ec41470_3400_1g1_2058 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_717 ec41470_3400_1g1_67 (ec41470_3400_1g1_2058 p r) (ec41470_3400_1g1_2772 p r)

private theorem ec41470_3400_1g1_2810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_427 p) (ec41470_3400_1g1_136 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1412 ec41470_3400_1g1_1337) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2462 p r (ec41470_3400_1g1_2671 p r)

private theorem ec41470_3400_1g1_2811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1412 ec41470_3400_1g1_1337) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2810 p r (ec41470_3400_1g1_331 p)

private theorem ec41470_3400_1g1_2842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1751) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1751 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_2811 p r)

private theorem ec41470_3400_1g1_2843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_708 (ec41470_3400_1g1_2048 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_708 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2048 p r) (ec41470_3400_1g1_2800 p r)

private theorem ec41470_3400_1g1_2844 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_173 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_708) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_708 (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_2048 p r) (ec41470_3400_1g1_2800 p r)

private theorem ec41470_3400_1g1_2867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1375 → @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1250 ec41470_3400_1g1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) ec41470_3400_1g1_1250 ec41470_3400_1g1_1375 (ec41470_3400_1g1_2844 p r)

private theorem ec41470_3400_1g1_2868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_696 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_2039 p r) (ec41470_3400_1g1_2843 p r)

private theorem ec41470_3400_1g1_2869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_696 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_2039 p r) (ec41470_3400_1g1_2843 p r)

private theorem ec41470_3400_1g1_2870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_696 (ec41470_3400_1g1_2039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_696 (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_2039 p r) (ec41470_3400_1g1_2843 p r)

private theorem ec41470_3400_1g1_2885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1157 → @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1245 ec41470_3400_1g1_1157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_428 p) ec41470_3400_1g1_1245 ec41470_3400_1g1_1157 (ec41470_3400_1g1_2869 p r)

private theorem ec41470_3400_1g1_2889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_417 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_686) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_686 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2034 p r) (ec41470_3400_1g1_2870 p r)

private theorem ec41470_3400_1g1_2890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_686 (ec41470_3400_1g1_2034 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_686 (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_2034 p r) (ec41470_3400_1g1_2870 p r)

private theorem ec41470_3400_1g1_2908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_162 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_671) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_671 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2024 p r) (ec41470_3400_1g1_2890 p r)

private theorem ec41470_3400_1g1_2909 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_671 (ec41470_3400_1g1_2024 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_671 (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_2024 p r) (ec41470_3400_1g1_2890 p r)

private theorem ec41470_3400_1g1_2935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_651) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_651 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_2017 p r) (ec41470_3400_1g1_2909 p r)

private theorem ec41470_3400_1g1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_651 (ec41470_3400_1g1_2017 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_651 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_2017 p r) (ec41470_3400_1g1_2909 p r)

private theorem ec41470_3400_1g1_2937 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_651) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_651 (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_2017 p r) (ec41470_3400_1g1_2909 p r)

private theorem ec41470_3400_1g1_2952 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_467 p))) ec41470_3400_1g1_1218 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2246 p r (ec41470_3400_1g1_467 p) ec41470_3400_1g1_1218 (ec41470_3400_1g1_2935 p r)

private theorem ec41470_3400_1g1_2953 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1399 → @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1215 ec41470_3400_1g1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) ec41470_3400_1g1_1215 ec41470_3400_1g1_1399 (ec41470_3400_1g1_2937 p r)

private theorem ec41470_3400_1g1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_687 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_646) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_646 (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_2004 p r) (ec41470_3400_1g1_2936 p r)

private theorem ec41470_3400_1g1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_646 (ec41470_3400_1g1_2004 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_646 (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_2004 p r) (ec41470_3400_1g1_2936 p r)

private theorem ec41470_3400_1g1_2975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1142 → @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1218 ec41470_3400_1g1_1142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_469 p) (ec41470_3400_1g1_504 p) ec41470_3400_1g1_1218 ec41470_3400_1g1_1142 (ec41470_3400_1g1_2952 p r)

private theorem ec41470_3400_1g1_2985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_623 (ec41470_3400_1g1_1986 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_623 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1986 p r) (ec41470_3400_1g1_2963 p r)

private theorem ec41470_3400_1g1_2986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_623) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_623 (ec41470_3400_1g1_578 p) (ec41470_3400_1g1_1986 p r) (ec41470_3400_1g1_2963 p r)

private theorem ec41470_3400_1g1_3007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_578 p))) ec41470_3400_1g1_1196 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2246 p r (ec41470_3400_1g1_578 p) ec41470_3400_1g1_1196 (ec41470_3400_1g1_2986 p r)

private theorem ec41470_3400_1g1_3010 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_608 (ec41470_3400_1g1_1980 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_608 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1980 p r) (ec41470_3400_1g1_2985 p r)

private theorem ec41470_3400_1g1_3011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_46 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_608) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_608 (ec41470_3400_1g1_46 p r) (ec41470_3400_1g1_1980 p r) (ec41470_3400_1g1_2985 p r)

private theorem ec41470_3400_1g1_3013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_99 p) (ec41470_3400_1g1_149 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1277 ec41470_3400_1g1_1395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2767 p r (ec41470_3400_1g1_2514 p r)

private theorem ec41470_3400_1g1_3014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1277 ec41470_3400_1g1_1395) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3013 p r (ec41470_3400_1g1_359 p)

private theorem ec41470_3400_1g1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1115 → @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1196 ec41470_3400_1g1_1115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_586 p) (ec41470_3400_1g1_607 p) ec41470_3400_1g1_1196 ec41470_3400_1g1_1115 (ec41470_3400_1g1_3007 p r)

private theorem ec41470_3400_1g1_3039 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1717) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1717 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3014 p r)

private theorem ec41470_3400_1g1_3044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_430 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_588) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_588 (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_1961 p r) (ec41470_3400_1g1_3010 p r)

private theorem ec41470_3400_1g1_3045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_588 (ec41470_3400_1g1_1961 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_588 (ec41470_3400_1g1_430 p) (ec41470_3400_1g1_1961 p r) (ec41470_3400_1g1_3010 p r)

private theorem ec41470_3400_1g1_3060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3400_1g1_430 p))) (Nat.mul (nat_lit 2) ec41470_3400_1g1_1178) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_430 p) ec41470_3400_1g1_1178 (nat_lit 2) (ec41470_3400_1g1_3044 p r)

private theorem ec41470_3400_1g1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_573 (ec41470_3400_1g1_1946 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_573 (ec41470_3400_1g1_576 p) (ec41470_3400_1g1_1946 p r) (ec41470_3400_1g1_3045 p r)

private theorem ec41470_3400_1g1_3082 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_687 p) ec41470_3400_1g1_1212 → @Eq Real (ec41470_3400_1g1_687 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3400_1g1_430 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1191 ec41470_3400_1g1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3400_1g1_430 p)) (ec41470_3400_1g1_687 p) ec41470_3400_1g1_1191 ec41470_3400_1g1_1212 (ec41470_3400_1g1_3060 p r)

private theorem ec41470_3400_1g1_3094 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_551 (ec41470_3400_1g1_1933 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_551 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1933 p r) (ec41470_3400_1g1_3076 p r)

private theorem ec41470_3400_1g1_3095 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_428 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_551) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_551 (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_1933 p r) (ec41470_3400_1g1_3076 p r)

private theorem ec41470_3400_1g1_3115 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_521) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_521 ec41470_3400_1g1_61 (ec41470_3400_1g1_1919 p r) (ec41470_3400_1g1_3094 p r)

private theorem ec41470_3400_1g1_3116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_521 (ec41470_3400_1g1_1919 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_521 ec41470_3400_1g1_61 (ec41470_3400_1g1_1919 p r) (ec41470_3400_1g1_3094 p r)

private theorem ec41470_3400_1g1_3134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_420 ec41470_3400_1g1_1049 → @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1147 ec41470_3400_1g1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r ec41470_3400_1g1_61 ec41470_3400_1g1_420 ec41470_3400_1g1_1147 ec41470_3400_1g1_1049 (ec41470_3400_1g1_3115 p r)

private theorem ec41470_3400_1g1_3136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_499 (ec41470_3400_1g1_1899 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_499 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1899 p r) (ec41470_3400_1g1_3116 p r)

private theorem ec41470_3400_1g1_3137 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_504 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_499) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_499 (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_1899 p r) (ec41470_3400_1g1_3116 p r)

private theorem ec41470_3400_1g1_3169 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_481 (ec41470_3400_1g1_1882 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_481 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1882 p r) (ec41470_3400_1g1_3136 p r)

private theorem ec41470_3400_1g1_3170 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_91 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_481) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_481 (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_1882 p r) (ec41470_3400_1g1_3136 p r)

private theorem ec41470_3400_1g1_3178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_173 p) (ec41470_3400_1g1_461 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1250 ec41470_3400_1g1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2867 p r (ec41470_3400_1g1_2561 p r)

private theorem ec41470_3400_1g1_3179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1250 ec41470_3400_1g1_1375) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3178 p r (ec41470_3400_1g1_777 p)

private theorem ec41470_3400_1g1_3192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_684 p) ec41470_3400_1g1_1400 → @LE.le Real Real.instLE (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_684 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1124 ec41470_3400_1g1_1400) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2249 p r (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_684 p) ec41470_3400_1g1_1124 ec41470_3400_1g1_1400 (ec41470_3400_1g1_3170 p r)

private theorem ec41470_3400_1g1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_447 (ec41470_3400_1g1_1838 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_447 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1838 p r) (ec41470_3400_1g1_3169 p r)

private theorem ec41470_3400_1g1_3195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_607 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_447) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_447 (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_1838 p r) (ec41470_3400_1g1_3169 p r)

private theorem ec41470_3400_1g1_3207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1698) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1698 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3179 p r)

private theorem ec41470_3400_1g1_3224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_419 (ec41470_3400_1g1_1721 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_419 (ec41470_3400_1g1_764 p) (ec41470_3400_1g1_1721 p r) (ec41470_3400_1g1_3193 p r)

private theorem ec41470_3400_1g1_3247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1677 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1704 ec41470_3400_1g1_1677) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1704 ec41470_3400_1g1_1677 Bool.false Bool.false (ec41470_3400_1g1_3207 p r)

private theorem ec41470_3400_1g1_3254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_473 p) (ec41470_3400_1g1_434 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1309 ec41470_3400_1g1_1297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2700 p r (ec41470_3400_1g1_2709 p r)

private theorem ec41470_3400_1g1_3255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1309 ec41470_3400_1g1_1297) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3254 p r (ec41470_3400_1g1_454 p)

private theorem ec41470_3400_1g1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_386 (ec41470_3400_1g1_1442 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_386 (ec41470_3400_1g1_1025 p) (ec41470_3400_1g1_1442 p r) (ec41470_3400_1g1_3224 p r)

private theorem ec41470_3400_1g1_3276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_467 p) (ec41470_3400_1g1_214 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1215 ec41470_3400_1g1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2953 p r (ec41470_3400_1g1_2524 p r)

private theorem ec41470_3400_1g1_3277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1215 ec41470_3400_1g1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3276 p r (ec41470_3400_1g1_363 p)

private theorem ec41470_3400_1g1_3295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 40166752255999)) ec41470_3400_1g1_1692) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1692 Bool.false (nat_lit 40166752255999) (ec41470_3400_1g1_3255 p r)

private theorem ec41470_3400_1g1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_374 (ec41470_3400_1g1_1331 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_374 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1331 p r) (ec41470_3400_1g1_3263 p r)

private theorem ec41470_3400_1g1_3302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_463 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_374) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_374 (ec41470_3400_1g1_463 p) (ec41470_3400_1g1_1331 p r) (ec41470_3400_1g1_3263 p r)

private theorem ec41470_3400_1g1_3314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1691) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1691 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3277 p r)

private theorem ec41470_3400_1g1_3329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_161 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_343) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_343 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1213 p r) (ec41470_3400_1g1_3301 p r)

private theorem ec41470_3400_1g1_3330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_343 (ec41470_3400_1g1_1213 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_343 (ec41470_3400_1g1_161 p) (ec41470_3400_1g1_1213 p r) (ec41470_3400_1g1_3301 p r)

private theorem ec41470_3400_1g1_3335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1700 ec41470_3400_1g1_1943) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1700 ec41470_3400_1g1_1943 Bool.false Bool.false (ec41470_3400_1g1_3295 p r)

private theorem ec41470_3400_1g1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1936 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1702 ec41470_3400_1g1_1936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1702 ec41470_3400_1g1_1936 Bool.false Bool.false (ec41470_3400_1g1_3314 p r)

private theorem ec41470_3400_1g1_3350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1g1_161 p))) (Nat.mul (nat_lit 10000) ec41470_3400_1g1_1060) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r (ec41470_3400_1g1_161 p) ec41470_3400_1g1_1060 (nat_lit 10000) (ec41470_3400_1g1_3329 p r)

private theorem ec41470_3400_1g1_3351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1g1_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r) (ec41470_3400_1g1_3330 p r)

private theorem ec41470_3400_1g1_3352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_325 (ec41470_3400_1g1_1006 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r) (ec41470_3400_1g1_3330 p r)

private theorem ec41470_3400_1g1_3353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_420 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_325) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_325 ec41470_3400_1g1_420 (ec41470_3400_1g1_1006 p r) (ec41470_3400_1g1_3330 p r)

private theorem ec41470_3400_1g1_3369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_264 (ec41470_3400_1g1_890 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_264 ec41470_3400_1g1_57 (ec41470_3400_1g1_890 p r) (ec41470_3400_1g1_3352 p r)

private theorem ec41470_3400_1g1_3370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1g1_420)) (Nat.mul (nat_lit 100) ec41470_3400_1g1_1054) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2245 p r ec41470_3400_1g1_420 ec41470_3400_1g1_1054 (nat_lit 100) (ec41470_3400_1g1_3351 p r)

private theorem ec41470_3400_1g1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_1027 → @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1075 ec41470_3400_1g1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2247 p r (ec41470_3400_1g1_210 p) (ec41470_3400_1g1_466 p) ec41470_3400_1g1_1075 ec41470_3400_1g1_1027 (ec41470_3400_1g1_3350 p r)

private theorem ec41470_3400_1g1_3384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_211 (ec41470_3400_1g1_676 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_211 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_676 p r) (ec41470_3400_1g1_3369 p r)

private theorem ec41470_3400_1g1_3385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (ec41470_3400_1g1_466 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_211) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_211 (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_676 p r) (ec41470_3400_1g1_3369 p r)

private theorem ec41470_3400_1g1_3387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_187 ec41470_3400_1g1_986 → @LT.lt Real Real.instLT ec41470_3400_1g1_441 ec41470_3400_1g1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1068 ec41470_3400_1g1_986) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r ec41470_3400_1g1_441 ec41470_3400_1g1_187 ec41470_3400_1g1_1068 ec41470_3400_1g1_986 (ec41470_3400_1g1_3370 p r)

private theorem ec41470_3400_1g1_3397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_164 (ec41470_3400_1g1_565 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_164 ec41470_3400_1g1_56 (ec41470_3400_1g1_565 p r) (ec41470_3400_1g1_3384 p r)

private theorem ec41470_3400_1g1_3401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_162 p) (ec41470_3400_1g1_883 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1353 ec41470_3400_1g1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2635 p r (ec41470_3400_1g1_2908 p r)

private theorem ec41470_3400_1g1_3403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1353 ec41470_3400_1g1_1229) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3401 p r (ec41470_3400_1g1_930 p)

private theorem ec41470_3400_1g1_3408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_480 p) (ec41470_3400_1g1_432 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1285 ec41470_3400_1g1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2747 p r (ec41470_3400_1g1_2771 p r)

private theorem ec41470_3400_1g1_3409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1285 ec41470_3400_1g1_1269) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3408 p r (ec41470_3400_1g1_455 p)

private theorem ec41470_3400_1g1_3412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1g1_127 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1g1_943 ec41470_3400_1g1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2242 p r ec41470_3400_1g1_74 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_404 (ec41470_3400_1g1_3397 p r)

private theorem ec41470_3400_1g1_3414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r) ec41470_3400_1g1_74 ec41470_3400_1g1_404 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2240 p r ec41470_3400_1g1_74 (ec41470_3400_1g1_127 p r) ec41470_3400_1g1_404 (ec41470_3400_1g1_3397 p r)

private theorem ec41470_3400_1g1_3426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1667) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1667 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3403 p r)

private theorem ec41470_3400_1g1_3429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 26323682758492159999999)) ec41470_3400_1g1_1663) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1663 Bool.false (nat_lit 26323682758492159999999) (ec41470_3400_1g1_3409 p r)

private theorem ec41470_3400_1g1_3432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1942344955693695750710223629815464132684800) ec41470_3400_1g1_943 (ec41470_3400_1g1_2234 p r)) ec41470_3400_1g1_124 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1g1_943 ec41470_3400_1g1_3) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2239 p r ec41470_3400_1g1_3 ec41470_3400_1g1_124 ec41470_3400_1g1_230 (ec41470_3400_1g1_3414 p r)

private theorem ec41470_3400_1g1_3434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1g1_91 p r) (ec41470_3400_1g1_684 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1124 ec41470_3400_1g1_1400) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3192 p r (ec41470_3400_1g1_2496 p r)

private theorem ec41470_3400_1g1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_1190 → @Eq Real (ec41470_3400_1g1_127 p r) (ec41470_3400_1g1_46 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_993 ec41470_3400_1g1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2243 p r (ec41470_3400_1g1_127 p r) (ec41470_3400_1g1_46 p r) ec41470_3400_1g1_993 ec41470_3400_1g1_1190 (ec41470_3400_1g1_3412 p r)

private theorem ec41470_3400_1g1_3441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1124 ec41470_3400_1g1_1400) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3434 p r (ec41470_3400_1g1_1301 p r)

private theorem ec41470_3400_1g1_3443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1724 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1672 ec41470_3400_1g1_1724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1672 ec41470_3400_1g1_1724 Bool.false Bool.false (ec41470_3400_1g1_3426 p r)

private theorem ec41470_3400_1g1_3451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_417 p) (ec41470_3400_1g1_121 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1340 ec41470_3400_1g1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2693 p r (ec41470_3400_1g1_2889 p r)

private theorem ec41470_3400_1g1_3452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1340 ec41470_3400_1g1_1234) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3451 p r (ec41470_3400_1g1_332 p)

private theorem ec41470_3400_1g1_3457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1g1_2238 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3400_1g1_124) (Nat.mul (nat_lit 70) ec41470_3400_1g1_963) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2254 p r (nat_lit 70) (ec41470_3400_1g1_3432 p r)

private theorem ec41470_3400_1g1_3460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1648) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1648 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3441 p r)

private theorem ec41470_3400_1g1_3467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1665) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1665 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3452 p r)

private theorem ec41470_3400_1g1_3468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add (nat_lit 0) ec41470_3400_1g1_963) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2244 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1g1_124 (nat_lit 0) ec41470_3400_1g1_963 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1g1_2238 p r)) (ec41470_3400_1g1_3432 p r)

private theorem ec41470_3400_1g1_3469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add (nat_lit 0) ec41470_3400_1g1_963) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3468 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3400_1g1_3471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1024 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1654 ec41470_3400_1g1_1024) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1654 ec41470_3400_1g1_1024 Bool.false Bool.true (ec41470_3400_1g1_3460 p r)

private theorem ec41470_3400_1g1_3475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 485586238923423937598540108790332743024639)) ec41470_3400_1g1_998) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_998 Bool.true (nat_lit 485586238923423937598540108790332743024639) (ec41470_3400_1g1_3469 p r)

private theorem ec41470_3400_1g1_3490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_180 p) (ec41470_3400_1g1_138 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1279 ec41470_3400_1g1_1246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2785 p r (ec41470_3400_1g1_2868 p r)

private theorem ec41470_3400_1g1_3491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1279 ec41470_3400_1g1_1246) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3490 p r (ec41470_3400_1g1_113 p)

private theorem ec41470_3400_1g1_3499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1649) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1649 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3491 p r)

private theorem ec41470_3400_1g1_3515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1673 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1653 ec41470_3400_1g1_1673) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1653 ec41470_3400_1g1_1673 Bool.false Bool.false (ec41470_3400_1g1_3499 p r)

private theorem ec41470_3400_1g1_3526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_461 p) (ec41470_3400_1g1_463 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1377 ec41470_3400_1g1_1080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2571 p r (ec41470_3400_1g1_3302 p r)

private theorem ec41470_3400_1g1_3527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1377 ec41470_3400_1g1_1080) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3526 p r (ec41470_3400_1g1_721 p)

private theorem ec41470_3400_1g1_3534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1609) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1609 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3527 p r)

private theorem ec41470_3400_1g1_3540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1759 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1623 ec41470_3400_1g1_1759) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1623 ec41470_3400_1g1_1759 Bool.false Bool.false (ec41470_3400_1g1_3534 p r)

private theorem ec41470_3400_1g1_3596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_428 p) (ec41470_3400_1g1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1245 ec41470_3400_1g1_1157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2885 p r (ec41470_3400_1g1_3095 p r)

private theorem ec41470_3400_1g1_3597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1245 ec41470_3400_1g1_1157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3596 p r (ec41470_3400_1g1_840 p)

private theorem ec41470_3400_1g1_3603 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1575) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1575 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3597 p r)

private theorem ec41470_3400_1g1_3625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_687 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec41470_3400_1g1_430 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1191 ec41470_3400_1g1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3082 p r (ec41470_3400_1g1_2961 p r)

private theorem ec41470_3400_1g1_3626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1191 ec41470_3400_1g1_1212) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3625 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1g1_687 p) (ec41470_3400_1g1_430 p) Bool.false (nat_lit 2) (nat_lit 0) (ec41470_3400_1g1_685 p))

private theorem ec41470_3400_1g1_3633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 22439532799)) ec41470_3400_1g1_1571) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1571 Bool.false (nat_lit 22439532799) (ec41470_3400_1g1_3626 p r)

private theorem ec41470_3400_1g1_3637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1577 ec41470_3400_1g1_1755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1577 ec41470_3400_1g1_1755 Bool.false Bool.false (ec41470_3400_1g1_3633 p r)

private theorem ec41470_3400_1g1_3644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_504 p) (ec41470_3400_1g1_469 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1218 ec41470_3400_1g1_1142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2975 p r (ec41470_3400_1g1_3137 p r)

private theorem ec41470_3400_1g1_3645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1218 ec41470_3400_1g1_1142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3644 p r (ec41470_3400_1g1_468 p)

private theorem ec41470_3400_1g1_3649 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1555) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1555 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3645 p r)

private theorem ec41470_3400_1g1_3665 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1901 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1563 ec41470_3400_1g1_1901) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1563 ec41470_3400_1g1_1901 Bool.false Bool.false (ec41470_3400_1g1_3649 p r)

private theorem ec41470_3400_1g1_3676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_607 p) (ec41470_3400_1g1_586 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1196 ec41470_3400_1g1_1115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3035 p r (ec41470_3400_1g1_3195 p r)

private theorem ec41470_3400_1g1_3677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1196 ec41470_3400_1g1_1115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3676 p r (ec41470_3400_1g1_581 p)

private theorem ec41470_3400_1g1_3678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1541) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1541 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3677 p r)

private theorem ec41470_3400_1g1_3715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1623 ec41470_3400_1g1_1759) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3540 p r (ec41470_3400_1g1_2748 p r)

private theorem ec41470_3400_1g1_3731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_127 p r) (ec41470_3400_1g1_46 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_993 ec41470_3400_1g1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3440 p r (ec41470_3400_1g1_3011 p r)

private theorem ec41470_3400_1g1_3732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_993 ec41470_3400_1g1_1190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3731 p r (ec41470_3400_1g1_69 p r)

private theorem ec41470_3400_1g1_3738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1g1_61 ec41470_3400_1g1_420 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1147 ec41470_3400_1g1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3134 p r (ec41470_3400_1g1_3353 p r)

private theorem ec41470_3400_1g1_3739 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1147 ec41470_3400_1g1_1049) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3738 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1g1_3741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 44879052799)) ec41470_3400_1g1_1495) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1495 Bool.false (nat_lit 44879052799) (ec41470_3400_1g1_3732 p r)

private theorem ec41470_3400_1g1_3743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1672 ec41470_3400_1g1_1724) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3443 p r (ec41470_3400_1g1_3039 p r)

private theorem ec41470_3400_1g1_3744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 224395263999)) ec41470_3400_1g1_1489) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1489 Bool.false (nat_lit 224395263999) (ec41470_3400_1g1_3739 p r)

private theorem ec41470_3400_1g1_3745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1544 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1504 ec41470_3400_1g1_1544) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1504 ec41470_3400_1g1_1544 Bool.false Bool.false (ec41470_3400_1g1_3741 p r)

private theorem ec41470_3400_1g1_3749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1581 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1505 ec41470_3400_1g1_1581) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1505 ec41470_3400_1g1_1581 Bool.false Bool.false (ec41470_3400_1g1_3744 p r)

private theorem ec41470_3400_1g1_3778 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1704 ec41470_3400_1g1_1677) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3247 p r (ec41470_3400_1g1_3429 p r)

private theorem ec41470_3400_1g1_3791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2013 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1941 ec41470_3400_1g1_2013) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1941 ec41470_3400_1g1_2013 Bool.false Bool.false (ec41470_3400_1g1_3778 p r)

private theorem ec41470_3400_1g1_3792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1g1_466 p) (ec41470_3400_1g1_210 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1075 ec41470_3400_1g1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3372 p r (ec41470_3400_1g1_3385 p r)

private theorem ec41470_3400_1g1_3793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1075 ec41470_3400_1g1_1027) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3792 p r (ec41470_3400_1g1_364 p)

private theorem ec41470_3400_1g1_3802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 2632368275849215999)) ec41470_3400_1g1_1462) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1462 Bool.false (nat_lit 2632368275849215999) (ec41470_3400_1g1_3793 p r)

private theorem ec41470_3400_1g1_3810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1891 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1468 ec41470_3400_1g1_1891) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1468 ec41470_3400_1g1_1891 Bool.false Bool.false (ec41470_3400_1g1_3802 p r)

private theorem ec41470_3400_1g1_3823 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1g1_441 ec41470_3400_1g1_187 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1068 ec41470_3400_1g1_986) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3387 p r (ec41470_3400_1g1_3457 p r)

private theorem ec41470_3400_1g1_3824 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1068 ec41470_3400_1g1_986) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3823 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_3400_1g1_3828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.mul (Nat.succ (nat_lit 2955706367)) ec41470_3400_1g1_1447) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2250 p r ec41470_3400_1g1_1447 Bool.true (nat_lit 2955706367) (ec41470_3400_1g1_3824 p r)

private theorem ec41470_3400_1g1_3829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1577 ec41470_3400_1g1_1755) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3637 p r (ec41470_3400_1g1_2842 p r)

private theorem ec41470_3400_1g1_3832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1942 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1455 ec41470_3400_1g1_1942) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1455 ec41470_3400_1g1_1942 Bool.true Bool.false (ec41470_3400_1g1_3828 p r)

private theorem ec41470_3400_1g1_3837 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1954 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1939 ec41470_3400_1g1_1954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1939 ec41470_3400_1g1_1954 Bool.false Bool.false (ec41470_3400_1g1_3829 p r)

private theorem ec41470_3400_1g1_3849 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1654 ec41470_3400_1g1_1024) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3471 p r (ec41470_3400_1g1_3475 p r)

private theorem ec41470_3400_1g1_3859 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_1990 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1829 ec41470_3400_1g1_1990) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1829 ec41470_3400_1g1_1990 Bool.true Bool.true (ec41470_3400_1g1_3849 p r)

private theorem ec41470_3400_1g1_3871 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1653 ec41470_3400_1g1_1673) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3515 p r (ec41470_3400_1g1_3467 p r)

private theorem ec41470_3400_1g1_3928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1700 ec41470_3400_1g1_1943) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3335 p r (ec41470_3400_1g1_3715 p r)

private theorem ec41470_3400_1g1_3957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1702 ec41470_3400_1g1_1936) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3341 p r (ec41470_3400_1g1_3871 p r)

private theorem ec41470_3400_1g1_3958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1505 ec41470_3400_1g1_1581) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3749 p r (ec41470_3400_1g1_3603 p r)

private theorem ec41470_3400_1g1_3968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1504 ec41470_3400_1g1_1544) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3745 p r (ec41470_3400_1g1_3678 p r)

private theorem ec41470_3400_1g1_3983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1455 ec41470_3400_1g1_1942) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3832 p r (ec41470_3400_1g1_3743 p r)

private theorem ec41470_3400_1g1_3996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1941 ec41470_3400_1g1_2013) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3791 p r (ec41470_3400_1g1_3928 p r)

private theorem ec41470_3400_1g1_4000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1563 ec41470_3400_1g1_1901) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3665 p r (ec41470_3400_1g1_3958 p r)

private theorem ec41470_3400_1g1_4003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2007 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1977 ec41470_3400_1g1_2007) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_1977 ec41470_3400_1g1_2007 Bool.false Bool.false (ec41470_3400_1g1_4000 p r)

private theorem ec41470_3400_1g1_4007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1468 ec41470_3400_1g1_1891) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3810 p r (ec41470_3400_1g1_3968 p r)

private theorem ec41470_3400_1g1_4018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1829 ec41470_3400_1g1_1990) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3859 p r (ec41470_3400_1g1_3983 p r)

private theorem ec41470_3400_1g1_4019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2087 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2050 ec41470_3400_1g1_2087) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2050 ec41470_3400_1g1_2087 Bool.true Bool.false (ec41470_3400_1g1_4018 p r)

private theorem ec41470_3400_1g1_4034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1939 ec41470_3400_1g1_1954) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_3837 p r (ec41470_3400_1g1_4007 p r)

private theorem ec41470_3400_1g1_4036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2100 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2061 ec41470_3400_1g1_2100) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2061 ec41470_3400_1g1_2100 Bool.false Bool.false (ec41470_3400_1g1_4034 p r)

private theorem ec41470_3400_1g1_4040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_1977 ec41470_3400_1g1_2007) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4003 p r (ec41470_3400_1g1_3957 p r)

private theorem ec41470_3400_1g1_4055 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2050 ec41470_3400_1g1_2087) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4019 p r (ec41470_3400_1g1_3996 p r)

private theorem ec41470_3400_1g1_4056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2175 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2162 ec41470_3400_1g1_2175) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2253 p r ec41470_3400_1g1_2162 ec41470_3400_1g1_2175 Bool.true Bool.false (ec41470_3400_1g1_4055 p r)

private theorem ec41470_3400_1g1_4064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2061 ec41470_3400_1g1_2100) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4036 p r (ec41470_3400_1g1_4040 p r)

private theorem ec41470_3400_1g1_4073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2162 ec41470_3400_1g1_2175) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_4056 p r (ec41470_3400_1g1_4064 p r)

private theorem ec41470_3400_1g1_4074_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) ec41470_3400_1g1_2294 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1g1_2238 p r) (Nat.add ec41470_3400_1g1_2285 ec41470_3400_1g1_2294) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1g1_2413 p r (ec41470_3400_1g1_4073 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4074_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1g1_4074_q842_oai
