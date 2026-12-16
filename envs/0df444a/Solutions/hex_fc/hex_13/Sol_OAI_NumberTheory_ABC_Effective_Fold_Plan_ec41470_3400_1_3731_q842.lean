-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:33:47.046562+00:00
-- url     : https://prove2.me/submissions/de90baf7-5509-4277-8d5c-50090dfef8a2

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_19.hex_d4.Def_OAIQ842AE009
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

private theorem ec41470_3400_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec41470_3400_1_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (@OAI.NumberTheory.ABC.Effective.Fold.Plan.bounds p r).2

private theorem ec41470_3400_1_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).2

private theorem ec41470_3400_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_9 p).1

private theorem ec41470_3400_1_63 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).1

private theorem ec41470_3400_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_48 p r))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_48 p r))) (ec41470_3400_1_48 p r)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_48 p r)

private theorem ec41470_3400_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_54 p).2

private theorem ec41470_3400_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec41470_3400_1_70 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.hub p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 214) (instOfNatNat (nat_lit 214)))))) (And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_53 p r).2

private theorem ec41470_3400_1_75 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r)) (And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_70 p r).2

private theorem ec41470_3400_1_76 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_48 p r))) (ec41470_3400_1_48 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_65 p r).2

private theorem ec41470_3400_1_78 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (@LE.le Real Real.instLE (ec41470_3400_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_1 p)

private theorem ec41470_3400_1_98 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.far p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_75 p r).2

private theorem ec41470_3400_1_107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_66 p).2.2

private theorem ec41470_3400_1_122 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_1 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_78 p).1

private theorem ec41470_3400_1_123 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).1

private theorem ec41470_3400_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_107 p).2

private theorem ec41470_3400_1_125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))) (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r)) (@LE.le Real Real.instLE (@OAI.NumberTheory.ABC.Effective.Fold.Plan.pad p r) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 100) (instOfNatNat (nat_lit 100)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ (ec41470_3400_1_98 p r).2

private theorem ec41470_3400_1_131 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_124 p).1

private theorem ec41470_3400_1_176 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec41470_3400_1_140 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec41470_3400_1_140 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec41470_3400_1_140

private theorem ec41470_3400_1_189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_111 p)

private theorem ec41470_3400_1_198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_87 p) → @LE.le Real Real.instLE (ec41470_3400_1_87 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec41470_3400_1_87 p)

private theorem ec41470_3400_1_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec41470_3400_1_113) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec41470_3400_1_113

private theorem ec41470_3400_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_84 ((by decide +kernel))).2

private theorem ec41470_3400_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_69 p ec41470_3400_1_91 ((by decide +kernel))).2

private theorem ec41470_3400_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_84 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_357 p).2.1

private theorem ec41470_3400_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_91)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_360 p).2.1

private theorem ec41470_3400_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_77 ((by decide +kernel))).2

private theorem ec41470_3400_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_111 p) → @LE.le Real Real.instLE (ec41470_3400_1_111 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_189 p ec41470_3400_1_94 ((by decide +kernel))).2

private theorem ec41470_3400_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_1 p) (ec41470_3400_1_111 p) (ec41470_3400_1_131 p)

private theorem ec41470_3400_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_87 p) ec41470_3400_1_83)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_83 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_87 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_198 p ec41470_3400_1_83 ((by decide +kernel))).2.2.1

private theorem ec41470_3400_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_94)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_433 p).2.1

private theorem ec41470_3400_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec41470_3400_1_111 p) ec41470_3400_1_77)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec41470_3400_1_77 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_111 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_432 p).2.1

private theorem ec41470_3400_1_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_510 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_510 p)

private theorem ec41470_3400_1_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_508 p))) (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec41470_3400_1_508 p)

private theorem ec41470_3400_1_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_508 p))) (ec41470_3400_1_508 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_521 p).2

private theorem ec41470_3400_1_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec41470_3400_1_508 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_521 p).1

private theorem ec41470_3400_1_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec41470_3400_1_510 p))) (ec41470_3400_1_510 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_519 p).2

private theorem ec41470_3400_1_549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_509 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (@LE.le Real Real.instLE (ec41470_3400_1_509 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_509 p)

private theorem ec41470_3400_1_550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_509 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_509 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_549 p).1

private theorem ec41470_3400_1_583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_481 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec41470_3400_1_481 p) (ec41470_3400_1_63 p)

private theorem ec41470_3400_1_628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec41470_3400_1_16 p)) (@Nat.cast Real Real.instNatCast (ec41470_3400_1_466 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec41470_3400_1_16 p) (ec41470_3400_1_466 p) (ec41470_3400_1_124 p).2.1

private theorem ec41470_3400_1_681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (And (@LT.lt Real Real.instLT (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec41470_3400_1_657 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (@LE.le Real Real.instLE (ec41470_3400_1_657 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec41470_3400_1_657 p)

private theorem ec41470_3400_1_684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec41470_3400_1_657 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_657 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_681 p).1

private theorem ec41470_3400_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec41470_3400_1_144 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 0) (ec41470_3400_1_176 (ec41470_3400_1_144 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec41470_3400_1_858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_513 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_514 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_513 p) (ec41470_3400_1_514 p) (ec41470_3400_1_203 p)

private theorem ec41470_3400_1_861 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_522 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec41470_3400_1_535 p) (ec41470_3400_1_55 p)

private theorem ec41470_3400_1_916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_156 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_513 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_156 p) (ec41470_3400_1_513 p) (ec41470_3400_1_628 p)

private theorem ec41470_3400_1_950 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec41470_3400_1_84) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec41470_3400_1_357 p).1 (ec41470_3400_1_861 p)

private theorem ec41470_3400_1_976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_468 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_144 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_468 p) (ec41470_3400_1_144 p) (ec41470_3400_1_811 p)

private theorem ec41470_3400_1_1083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_82 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_1024 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec41470_3400_1_82 p) (ec41470_3400_1_1024 p) (ec41470_3400_1_123 p)

private theorem ec41470_3400_1_1126 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_31 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec41470_3400_1_470 p) (ec41470_3400_1_31 p r) (ec41470_3400_1_950 p) (ec41470_3400_1_125 p r).1

private theorem ec41470_3400_1_1385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_31 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec41470_3400_1_807 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec41470_3400_1_31 p r) (ec41470_3400_1_807 p) (ec41470_3400_1_125 p r).2 (ec41470_3400_1_1126 p r)

private theorem ec41470_3400_1_2183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 976598022415821463316910285784542982988800) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 976598022415821463316910285784542982988800) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 976598022415821463316910285784542982988800) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)

private theorem ec41470_3400_1_2188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2194 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x : Real) (k : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x)) k :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2195 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2196 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2197 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec41470_3400_1_2185 p r)

private theorem ec41470_3400_1_2204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_140 ec41470_3400_1_1103 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec41470_3400_1_140) (Nat.mul n ec41470_3400_1_1103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r ec41470_3400_1_140 ec41470_3400_1_1103

private theorem ec41470_3400_1_2274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1075 (ec41470_3400_1_2156 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1075 (ec41470_3400_1_445 p r) (ec41470_3400_1_2156 p r) (ec41470_3400_1_2184 p r)

private theorem ec41470_3400_1_2370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1065 (ec41470_3400_1_2152 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1065 ec41470_3400_1_57 (ec41470_3400_1_2152 p r) (ec41470_3400_1_2274 p r)

private theorem ec41470_3400_1_2387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2254 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2270 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2254 ec41470_3400_1_2270) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2254 ec41470_3400_1_2270

private theorem ec41470_3400_1_2388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) (t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2270 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2254 ec41470_3400_1_2270) (Bool.or Bool.true t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2387 p r Bool.true

private theorem ec41470_3400_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2254 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2270 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2254 ec41470_3400_1_2270) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2388 p r Bool.true

private theorem ec41470_3400_1_2439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1061 (ec41470_3400_1_2146 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1061 (ec41470_3400_1_602 p r) (ec41470_3400_1_2146 p r) (ec41470_3400_1_2370 p r)

private theorem ec41470_3400_1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_498 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1048) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r) (ec41470_3400_1_2439 p r)

private theorem ec41470_3400_1_2463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1048 (ec41470_3400_1_2144 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1048 (ec41470_3400_1_498 p) (ec41470_3400_1_2144 p r) (ec41470_3400_1_2439 p r)

private theorem ec41470_3400_1_2483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_155 p) ec41470_3400_1_1390 → @Eq Real (ec41470_3400_1_498 p) (ec41470_3400_1_155 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1472 ec41470_3400_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_498 p) (ec41470_3400_1_155 p) ec41470_3400_1_1472 ec41470_3400_1_1390 (ec41470_3400_1_2462 p r)

private theorem ec41470_3400_1_2492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1040 (ec41470_3400_1_2135 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1040 (ec41470_3400_1_1226 p) (ec41470_3400_1_2135 p r) (ec41470_3400_1_2463 p r)

private theorem ec41470_3400_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_814 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1027) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r) (ec41470_3400_1_2492 p r)

private theorem ec41470_3400_1_2509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1027 (ec41470_3400_1_2130 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1027 (ec41470_3400_1_814 p) (ec41470_3400_1_2130 p r) (ec41470_3400_1_2492 p r)

private theorem ec41470_3400_1_2520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_180 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_1007) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r) (ec41470_3400_1_2509 p r)

private theorem ec41470_3400_1_2521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_180 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_1007) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r) (ec41470_3400_1_2509 p r)

private theorem ec41470_3400_1_2522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_1007 (ec41470_3400_1_2128 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_1007 (ec41470_3400_1_180 p) (ec41470_3400_1_2128 p r) (ec41470_3400_1_2509 p r)

private theorem ec41470_3400_1_2528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 214) (ec41470_3400_1_180 p))) (Nat.mul (nat_lit 214) ec41470_3400_1_1451) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_180 p) ec41470_3400_1_1451 (nat_lit 214) (ec41470_3400_1_2520 p r)

private theorem ec41470_3400_1_2529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec41470_3400_1_180 p)) (Nat.mul (nat_lit 3) ec41470_3400_1_1450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r (ec41470_3400_1_180 p) ec41470_3400_1_1450 (nat_lit 3) (ec41470_3400_1_2521 p r)

private theorem ec41470_3400_1_2533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_543 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_993) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r) (ec41470_3400_1_2522 p r)

private theorem ec41470_3400_1_2534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_993 (ec41470_3400_1_2121 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_993 (ec41470_3400_1_543 p) (ec41470_3400_1_2121 p r) (ec41470_3400_1_2522 p r)

private theorem ec41470_3400_1_2538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_543 p) ec41470_3400_1_1445 → @Eq Real (ec41470_3400_1_543 p) (ec41470_3400_1_270 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1455 ec41470_3400_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_270 p) (ec41470_3400_1_543 p) ec41470_3400_1_1455 ec41470_3400_1_1445 (ec41470_3400_1_2528 p r)

private theorem ec41470_3400_1_2549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_980 (ec41470_3400_1_2118 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_980 (ec41470_3400_1_115 p r) (ec41470_3400_1_2118 p r) (ec41470_3400_1_2534 p r)

private theorem ec41470_3400_1_2565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_973 (ec41470_3400_1_2113 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_973 (ec41470_3400_1_187 p) (ec41470_3400_1_2113 p r) (ec41470_3400_1_2549 p r)

private theorem ec41470_3400_1_2581 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_959 (ec41470_3400_1_2107 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_959 (ec41470_3400_1_956 p) (ec41470_3400_1_2107 p r) (ec41470_3400_1_2565 p r)

private theorem ec41470_3400_1_2599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_1035 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_949) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r) (ec41470_3400_1_2581 p r)

private theorem ec41470_3400_1_2601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_949 (ec41470_3400_1_2098 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_949 (ec41470_3400_1_1035 p) (ec41470_3400_1_2098 p r) (ec41470_3400_1_2581 p r)

private theorem ec41470_3400_1_2607 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_186 p) ec41470_3400_1_1308 → @Eq Real (ec41470_3400_1_186 p) (ec41470_3400_1_1035 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1409 ec41470_3400_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_1035 p) (ec41470_3400_1_186 p) ec41470_3400_1_1409 ec41470_3400_1_1308 (ec41470_3400_1_2599 p r)

private theorem ec41470_3400_1_2611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_548 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_945) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r) (ec41470_3400_1_2601 p r)

private theorem ec41470_3400_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_945 (ec41470_3400_1_2090 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r) (ec41470_3400_1_2601 p r)

private theorem ec41470_3400_1_2613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_548 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_945) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_945 (ec41470_3400_1_548 p) (ec41470_3400_1_2090 p r) (ec41470_3400_1_2601 p r)

private theorem ec41470_3400_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_544 p) ec41470_3400_1_1197 → @Eq Real (ec41470_3400_1_548 p) (ec41470_3400_1_544 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1404 ec41470_3400_1_1197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_548 p) (ec41470_3400_1_544 p) ec41470_3400_1_1404 ec41470_3400_1_1197 (ec41470_3400_1_2611 p r)

private theorem ec41470_3400_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_928) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r) (ec41470_3400_1_2612 p r)

private theorem ec41470_3400_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_928 (ec41470_3400_1_2083 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_928 (ec41470_3400_1_71 p) (ec41470_3400_1_2083 p r) (ec41470_3400_1_2612 p r)

private theorem ec41470_3400_1_2633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_918 (ec41470_3400_1_2074 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_918 (ec41470_3400_1_883 p) (ec41470_3400_1_2074 p r) (ec41470_3400_1_2625 p r)

private theorem ec41470_3400_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2646 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_56 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_912) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_912 (ec41470_3400_1_2070 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_912 (ec41470_3400_1_56 p) (ec41470_3400_1_2070 p r) (ec41470_3400_1_2633 p r)

private theorem ec41470_3400_1_2654 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec41470_3400_1_56 p)) (Nat.mul (nat_lit 100) ec41470_3400_1_1373) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2189 p r (ec41470_3400_1_56 p) ec41470_3400_1_1373 (nat_lit 100) (ec41470_3400_1_2645 p r)

private theorem ec41470_3400_1_2655 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec41470_3400_1_56 p))) (Nat.mul (nat_lit 1000) ec41470_3400_1_1376) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_56 p) ec41470_3400_1_1376 (nat_lit 1000) (ec41470_3400_1_2646 p r)

private theorem ec41470_3400_1_2656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_894 (ec41470_3400_1_2059 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r) (ec41470_3400_1_2647 p r)

private theorem ec41470_3400_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_504 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r) (ec41470_3400_1_2647 p r)

private theorem ec41470_3400_1_2658 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_504 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_894) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_894 (ec41470_3400_1_504 p) (ec41470_3400_1_2059 p r) (ec41470_3400_1_2647 p r)

private theorem ec41470_3400_1_2666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_504 p) ec41470_3400_1_1368 → @Eq Real (ec41470_3400_1_504 p) (ec41470_3400_1_152 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1388 ec41470_3400_1_1368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_152 p) (ec41470_3400_1_504 p) ec41470_3400_1_1388 ec41470_3400_1_1368 (ec41470_3400_1_2655 p r)

private theorem ec41470_3400_1_2668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_71 p) ec41470_3400_1_1392 → @Eq Real (ec41470_3400_1_71 p) (ec41470_3400_1_504 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1367 ec41470_3400_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_504 p) (ec41470_3400_1_71 p) ec41470_3400_1_1367 ec41470_3400_1_1392 (ec41470_3400_1_2657 p r)

private theorem ec41470_3400_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_865 (ec41470_3400_1_2052 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r) (ec41470_3400_1_2656 p r)

private theorem ec41470_3400_1_2672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_508 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_865) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_865 (ec41470_3400_1_508 p) (ec41470_3400_1_2052 p r) (ec41470_3400_1_2656 p r)

private theorem ec41470_3400_1_2680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_543 p) (ec41470_3400_1_270 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1455 ec41470_3400_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2538 p r (ec41470_3400_1_2533 p r)

private theorem ec41470_3400_1_2681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1455 ec41470_3400_1_1445) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2680 p r (ec41470_3400_1_442 p)

private theorem ec41470_3400_1_2683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_556 p) ec41470_3400_1_1358 → @Eq Real (ec41470_3400_1_556 p) (ec41470_3400_1_508 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1363 ec41470_3400_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_508 p) (ec41470_3400_1_556 p) ec41470_3400_1_1363 ec41470_3400_1_1358 (ec41470_3400_1_2672 p r)

private theorem ec41470_3400_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_854 (ec41470_3400_1_2045 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r) (ec41470_3400_1_2670 p r)

private theorem ec41470_3400_1_2688 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_556 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_854) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_854 (ec41470_3400_1_556 p) (ec41470_3400_1_2045 p r) (ec41470_3400_1_2670 p r)

private theorem ec41470_3400_1_2698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 419430399)) ec41470_3400_1_1769) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1769 Bool.false (nat_lit 419430399) (ec41470_3400_1_2681 p r)

private theorem ec41470_3400_1_2704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_510 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_841) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r) (ec41470_3400_1_2687 p r)

private theorem ec41470_3400_1_2705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_841 (ec41470_3400_1_2037 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_841 (ec41470_3400_1_510 p) (ec41470_3400_1_2037 p r) (ec41470_3400_1_2687 p r)

private theorem ec41470_3400_1_2719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_557 p) ec41470_3400_1_1346 → @Eq Real (ec41470_3400_1_557 p) (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1351 ec41470_3400_1_1346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_510 p) (ec41470_3400_1_557 p) ec41470_3400_1_1351 ec41470_3400_1_1346 (ec41470_3400_1_2704 p r)

private theorem ec41470_3400_1_2720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_831 (ec41470_3400_1_2031 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r) (ec41470_3400_1_2705 p r)

private theorem ec41470_3400_1_2721 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_557 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_831) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_831 (ec41470_3400_1_557 p) (ec41470_3400_1_2031 p r) (ec41470_3400_1_2705 p r)

private theorem ec41470_3400_1_2736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_112 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_819) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r) (ec41470_3400_1_2720 p r)

private theorem ec41470_3400_1_2737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_819 (ec41470_3400_1_2026 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r) (ec41470_3400_1_2720 p r)

private theorem ec41470_3400_1_2738 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_819) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_819 (ec41470_3400_1_112 p) (ec41470_3400_1_2026 p r) (ec41470_3400_1_2720 p r)

private theorem ec41470_3400_1_2746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_112 p))) ec41470_3400_1_1338 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2194 p r (ec41470_3400_1_112 p) ec41470_3400_1_1338 (ec41470_3400_1_2736 p r)

private theorem ec41470_3400_1_2747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_180 p) ec41470_3400_1_1450 → @Eq Real (ec41470_3400_1_112 p) (ec41470_3400_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1339 ec41470_3400_1_1450) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_112 p) (ec41470_3400_1_180 p) ec41470_3400_1_1339 ec41470_3400_1_1450 (ec41470_3400_1_2738 p r)

private theorem ec41470_3400_1_2752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_799 (ec41470_3400_1_2022 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_799 ec41470_3400_1_73 (ec41470_3400_1_2022 p r) (ec41470_3400_1_2737 p r)

private theorem ec41470_3400_1_2762 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_211 p) ec41470_3400_1_1312 → @Eq Real (ec41470_3400_1_211 p) (ec41470_3400_1_150 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1338 ec41470_3400_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_150 p) (ec41470_3400_1_211 p) ec41470_3400_1_1338 ec41470_3400_1_1312 (ec41470_3400_1_2746 p r)

private theorem ec41470_3400_1_2767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_498 p) (ec41470_3400_1_155 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1472 ec41470_3400_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2483 p r (ec41470_3400_1_2654 p r)

private theorem ec41470_3400_1_2768 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1472 ec41470_3400_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2767 p r (ec41470_3400_1_399 p)

private theorem ec41470_3400_1_2770 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_212 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_780) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r) (ec41470_3400_1_2752 p r)

private theorem ec41470_3400_1_2772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_780 (ec41470_3400_1_2009 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_780 (ec41470_3400_1_212 p) (ec41470_3400_1_2009 p r) (ec41470_3400_1_2752 p r)

private theorem ec41470_3400_1_2787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1754) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1754 Bool.false (nat_lit 22439526399) (ec41470_3400_1_2768 p r)

private theorem ec41470_3400_1_2789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_548 p) ec41470_3400_1_1399 → @Eq Real (ec41470_3400_1_212 p) (ec41470_3400_1_548 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1319 ec41470_3400_1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_212 p) (ec41470_3400_1_548 p) ec41470_3400_1_1319 ec41470_3400_1_1399 (ec41470_3400_1_2770 p r)

private theorem ec41470_3400_1_2794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_211 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r) (ec41470_3400_1_2772 p r)

private theorem ec41470_3400_1_2795 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_211 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_773) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r) (ec41470_3400_1_2772 p r)

private theorem ec41470_3400_1_2796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_773 (ec41470_3400_1_1995 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_773 (ec41470_3400_1_211 p) (ec41470_3400_1_1995 p r) (ec41470_3400_1_2772 p r)

private theorem ec41470_3400_1_2807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1885 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1757 ec41470_3400_1_1885) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1757 ec41470_3400_1_1885 Bool.false Bool.false (ec41470_3400_1_2787 p r)

private theorem ec41470_3400_1_2808 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_506 p) ec41470_3400_1_1265 → @Eq Real (ec41470_3400_1_506 p) (ec41470_3400_1_211 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1313 ec41470_3400_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_211 p) (ec41470_3400_1_506 p) ec41470_3400_1_1313 ec41470_3400_1_1265 (ec41470_3400_1_2795 p r)

private theorem ec41470_3400_1_2813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_186 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_733) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r) (ec41470_3400_1_2796 p r)

private theorem ec41470_3400_1_2814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_733 (ec41470_3400_1_1986 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_733 (ec41470_3400_1_186 p) (ec41470_3400_1_1986 p r) (ec41470_3400_1_2796 p r)

private theorem ec41470_3400_1_2827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_546 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_721) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r) (ec41470_3400_1_2814 p r)

private theorem ec41470_3400_1_2828 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_546 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_721) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r) (ec41470_3400_1_2814 p r)

private theorem ec41470_3400_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_721 (ec41470_3400_1_1979 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_721 (ec41470_3400_1_546 p) (ec41470_3400_1_1979 p r) (ec41470_3400_1_2814 p r)

private theorem ec41470_3400_1_2835 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_546 p))) ec41470_3400_1_1294 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2194 p r (ec41470_3400_1_546 p) ec41470_3400_1_1294 (ec41470_3400_1_2828 p r)

private theorem ec41470_3400_1_2839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_269 p) ec41470_3400_1_1458 → @Eq Real (ec41470_3400_1_546 p) (ec41470_3400_1_269 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1299 ec41470_3400_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_546 p) (ec41470_3400_1_269 p) ec41470_3400_1_1299 ec41470_3400_1_1458 (ec41470_3400_1_2827 p r)

private theorem ec41470_3400_1_2840 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_683 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_696) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r) (ec41470_3400_1_2829 p r)

private theorem ec41470_3400_1_2841 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_696 (ec41470_3400_1_1970 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_696 (ec41470_3400_1_683 p) (ec41470_3400_1_1970 p r) (ec41470_3400_1_2829 p r)

private theorem ec41470_3400_1_2848 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_580 p) ec41470_3400_1_1247 → @Eq Real (ec41470_3400_1_580 p) (ec41470_3400_1_561 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1294 ec41470_3400_1_1247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_561 p) (ec41470_3400_1_580 p) ec41470_3400_1_1294 ec41470_3400_1_1247 (ec41470_3400_1_2835 p r)

private theorem ec41470_3400_1_2851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_683 p))) ec41470_3400_1_1289 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2194 p r (ec41470_3400_1_683 p) ec41470_3400_1_1289 (ec41470_3400_1_2840 p r)

private theorem ec41470_3400_1_2856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_48 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2858 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_679 (ec41470_3400_1_1964 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_679 (ec41470_3400_1_48 p r) (ec41470_3400_1_1964 p r) (ec41470_3400_1_2841 p r)

private theorem ec41470_3400_1_2864 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_720 p) ec41470_3400_1_1231 → @Eq Real (ec41470_3400_1_720 p) (ec41470_3400_1_694 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1289 ec41470_3400_1_1231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_694 p) (ec41470_3400_1_720 p) ec41470_3400_1_1289 ec41470_3400_1_1231 (ec41470_3400_1_2851 p r)

private theorem ec41470_3400_1_2868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_646 (ec41470_3400_1_1941 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_646 (ec41470_3400_1_437 p) (ec41470_3400_1_1941 p r) (ec41470_3400_1_2858 p r)

private theorem ec41470_3400_1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_506 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_618) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r) (ec41470_3400_1_2868 p r)

private theorem ec41470_3400_1_2883 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_618 (ec41470_3400_1_1932 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_618 (ec41470_3400_1_506 p) (ec41470_3400_1_1932 p r) (ec41470_3400_1_2868 p r)

private theorem ec41470_3400_1_2898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_578 (ec41470_3400_1_1919 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r) (ec41470_3400_1_2883 p r)

private theorem ec41470_3400_1_2899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_578) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_578 ec41470_3400_1_58 (ec41470_3400_1_1919 p r) (ec41470_3400_1_2883 p r)

private theorem ec41470_3400_1_2917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_503 ec41470_3400_1_1180 → @Eq Real ec41470_3400_1_58 ec41470_3400_1_503 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1256 ec41470_3400_1_1180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r ec41470_3400_1_58 ec41470_3400_1_503 ec41470_3400_1_1256 ec41470_3400_1_1180 (ec41470_3400_1_2899 p r)

private theorem ec41470_3400_1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_580 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_552) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r) (ec41470_3400_1_2898 p r)

private theorem ec41470_3400_1_2920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_552 (ec41470_3400_1_1884 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_552 (ec41470_3400_1_580 p) (ec41470_3400_1_1884 p r) (ec41470_3400_1_2898 p r)

private theorem ec41470_3400_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_529 (ec41470_3400_1_1858 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r) (ec41470_3400_1_2920 p r)

private theorem ec41470_3400_1_2936 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_104 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_529 (ec41470_3400_1_104 p r) (ec41470_3400_1_1858 p r) (ec41470_3400_1_2920 p r)

private theorem ec41470_3400_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_112 p) (ec41470_3400_1_180 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1339 ec41470_3400_1_1450) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2747 p r (ec41470_3400_1_2521 p r)

private theorem ec41470_3400_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1339 ec41470_3400_1_1450) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2945 p r (ec41470_3400_1_435 p)

private theorem ec41470_3400_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_814 p) ec41470_3400_1_1454 → @LE.le Real Real.instLE (ec41470_3400_1_104 p r) (ec41470_3400_1_814 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1239 ec41470_3400_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2197 p r (ec41470_3400_1_104 p r) (ec41470_3400_1_814 p) ec41470_3400_1_1239 ec41470_3400_1_1454 (ec41470_3400_1_2936 p r)

private theorem ec41470_3400_1_2948 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_720 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_499) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r) (ec41470_3400_1_2934 p r)

private theorem ec41470_3400_1_2949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_499 (ec41470_3400_1_1777 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_499 (ec41470_3400_1_720 p) (ec41470_3400_1_1777 p r) (ec41470_3400_1_2934 p r)

private theorem ec41470_3400_1_2959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1725) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1725 Bool.false (nat_lit 22439526399) (ec41470_3400_1_2946 p r)

private theorem ec41470_3400_1_2963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_479 (ec41470_3400_1_1658 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_479 (ec41470_3400_1_757 p) (ec41470_3400_1_1658 p r) (ec41470_3400_1_2949 p r)

private theorem ec41470_3400_1_2975 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1693 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1728 ec41470_3400_1_1693) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1728 ec41470_3400_1_1693 Bool.false Bool.false (ec41470_3400_1_2959 p r)

private theorem ec41470_3400_1_2978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_454 (ec41470_3400_1_1484 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_454 (ec41470_3400_1_1050 p) (ec41470_3400_1_1484 p r) (ec41470_3400_1_2963 p r)

private theorem ec41470_3400_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_425 (ec41470_3400_1_1328 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r) (ec41470_3400_1_2978 p r)

private theorem ec41470_3400_1_2991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_544 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_425) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_425 (ec41470_3400_1_544 p) (ec41470_3400_1_1328 p r) (ec41470_3400_1_2978 p r)

private theorem ec41470_3400_1_2999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_71 p) (ec41470_3400_1_504 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1367 ec41470_3400_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2668 p r (ec41470_3400_1_2623 p r)

private theorem ec41470_3400_1_3000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1367 ec41470_3400_1_1392) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2999 p r (ec41470_3400_1_583 p)

private theorem ec41470_3400_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_390 (ec41470_3400_1_1237 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r) (ec41470_3400_1_2990 p r)

private theorem ec41470_3400_1_3006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_188 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_390) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_390 (ec41470_3400_1_188 p) (ec41470_3400_1_1237 p r) (ec41470_3400_1_2990 p r)

private theorem ec41470_3400_1_3018 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1710) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1710 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3000 p r)

private theorem ec41470_3400_1_3023 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_503 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_300) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3024 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_300 (ec41470_3400_1_1039 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec41470_3400_1_503) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_300) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_300 ec41470_3400_1_503 (ec41470_3400_1_1039 p r) (ec41470_3400_1_3005 p r)

private theorem ec41470_3400_1_3026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec41470_3400_1_188 p))) (Nat.mul (nat_lit 10000) ec41470_3400_1_1184) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r (ec41470_3400_1_188 p) ec41470_3400_1_1184 (nat_lit 10000) (ec41470_3400_1_3006 p r)

private theorem ec41470_3400_1_3034 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1688 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1720 ec41470_3400_1_1688) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1720 ec41470_3400_1_1688 Bool.false Bool.false (ec41470_3400_1_3018 p r)

private theorem ec41470_3400_1_3035 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_268 (ec41470_3400_1_810 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r) (ec41470_3400_1_3024 p r)

private theorem ec41470_3400_1_3036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (ec41470_3400_1_547 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_268) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_268 (ec41470_3400_1_547 p) (ec41470_3400_1_810 p r) (ec41470_3400_1_3024 p r)

private theorem ec41470_3400_1_3041 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec41470_3400_1_503)) (Nat.mul (nat_lit 100) ec41470_3400_1_1174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2191 p r ec41470_3400_1_503 ec41470_3400_1_1174 (nat_lit 100) (ec41470_3400_1_3025 p r)

private theorem ec41470_3400_1_3048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_547 p) ec41470_3400_1_1172 → @Eq Real (ec41470_3400_1_547 p) (ec41470_3400_1_258 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1203 ec41470_3400_1_1172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2198 p r (ec41470_3400_1_258 p) (ec41470_3400_1_547 p) ec41470_3400_1_1203 ec41470_3400_1_1172 (ec41470_3400_1_3026 p r)

private theorem ec41470_3400_1_3052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_546 p) (ec41470_3400_1_269 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1299 ec41470_3400_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2839 p r (ec41470_3400_1_2529 p r)

private theorem ec41470_3400_1_3053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1299 ec41470_3400_1_1458) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3052 p r (ec41470_3400_1_441 p)

private theorem ec41470_3400_1_3060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_167 (ec41470_3400_1_675 p r) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_167 ec41470_3400_1_61 (ec41470_3400_1_675 p r) (ec41470_3400_1_3035 p r)

private theorem ec41470_3400_1_3065 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) ec41470_3400_1_208 ec41470_3400_1_1134 → @LT.lt Real Real.instLT ec41470_3400_1_523 ec41470_3400_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1185 ec41470_3400_1_1134) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r ec41470_3400_1_523 ec41470_3400_1_208 ec41470_3400_1_1185 ec41470_3400_1_1134 (ec41470_3400_1_3041 p r)

private theorem ec41470_3400_1_3072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_504 p) (ec41470_3400_1_152 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1388 ec41470_3400_1_1368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2666 p r (ec41470_3400_1_2658 p r)

private theorem ec41470_3400_1_3073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1702) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1702 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3053 p r)

private theorem ec41470_3400_1_3074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1388 ec41470_3400_1_1368) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3072 p r (ec41470_3400_1_401 p)

private theorem ec41470_3400_1_3083 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec41470_3400_1_148 p r)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec41470_3400_1_1084 ec41470_3400_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2187 p r ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489 (ec41470_3400_1_3060 p r)

private theorem ec41470_3400_1_3084 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r) ec41470_3400_1_108 ec41470_3400_1_489 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2183 p r ec41470_3400_1_108 (ec41470_3400_1_148 p r) ec41470_3400_1_489 (ec41470_3400_1_3060 p r)

private theorem ec41470_3400_1_3099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1705) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1705 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3074 p r)

private theorem ec41470_3400_1_3101 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1647 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1707 ec41470_3400_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1707 ec41470_3400_1_1647 Bool.false Bool.false (ec41470_3400_1_3073 p r)

private theorem ec41470_3400_1_3105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 976598022415821463316910285784542982988800) ec41470_3400_1_1084 (ec41470_3400_1_2160 p r)) ec41470_3400_1_140 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec41470_3400_1_1084 ec41470_3400_1_24) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2186 p r ec41470_3400_1_24 ec41470_3400_1_140 ec41470_3400_1_267 (ec41470_3400_1_3084 p r)

private theorem ec41470_3400_1_3110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (ec41470_3400_1_48 p r) ec41470_3400_1_1285 → @Eq Real (ec41470_3400_1_148 p r) (ec41470_3400_1_48 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1136 ec41470_3400_1_1285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2196 p r (ec41470_3400_1_148 p r) (ec41470_3400_1_48 p r) ec41470_3400_1_1136 ec41470_3400_1_1285 (ec41470_3400_1_3083 p r)

private theorem ec41470_3400_1_3130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec41470_3400_1_2185 p r) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec41470_3400_1_140) (Nat.mul (nat_lit 70) ec41470_3400_1_1103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2204 p r (nat_lit 70) (ec41470_3400_1_3105 p r)

private theorem ec41470_3400_1_3143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add (nat_lit 0) ec41470_3400_1_1103) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2195 p r OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec41470_3400_1_140 (nat_lit 0) ec41470_3400_1_1103 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec41470_3400_1_2185 p r)) (ec41470_3400_1_3105 p r)

private theorem ec41470_3400_1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add (nat_lit 0) ec41470_3400_1_1103) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3143 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec41470_3400_1_3153 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_212 p) (ec41470_3400_1_548 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1319 ec41470_3400_1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2789 p r (ec41470_3400_1_2613 p r)

private theorem ec41470_3400_1_3154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1319 ec41470_3400_1_1399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3153 p r (ec41470_3400_1_916 p)

private theorem ec41470_3400_1_3161 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LE.le Real Real.instLE (ec41470_3400_1_104 p r) (ec41470_3400_1_814 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1239 ec41470_3400_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2947 p r (ec41470_3400_1_2508 p r)

private theorem ec41470_3400_1_3162 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1239 ec41470_3400_1_1454) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3161 p r (ec41470_3400_1_1385 p r)

private theorem ec41470_3400_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 244149505603955365789498957592992565329919)) ec41470_3400_1_1135) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1135 Bool.true (nat_lit 244149505603955365789498957592992565329919) (ec41470_3400_1_3144 p r)

private theorem ec41470_3400_1_3167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_556 p) (ec41470_3400_1_508 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1363 ec41470_3400_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2683 p r (ec41470_3400_1_2688 p r)

private theorem ec41470_3400_1_3168 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1363 ec41470_3400_1_1358) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3167 p r (ec41470_3400_1_534 p)

private theorem ec41470_3400_1_3176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_186 p) (ec41470_3400_1_1035 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1409 ec41470_3400_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2607 p r (ec41470_3400_1_2813 p r)

private theorem ec41470_3400_1_3177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1409 ec41470_3400_1_1308) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3176 p r (ec41470_3400_1_1083 p)

private theorem ec41470_3400_1_3179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1685) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1685 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3154 p r)

private theorem ec41470_3400_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1672 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3162 p r)

private theorem ec41470_3400_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 20195573759999)) ec41470_3400_1_1687) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1687 Bool.false (nat_lit 20195573759999) (ec41470_3400_1_3168 p r)

private theorem ec41470_3400_1_3199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1682) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1682 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3177 p r)

private theorem ec41470_3400_1_3208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1158 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1680 ec41470_3400_1_1158) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1680 ec41470_3400_1_1158 Bool.false Bool.true (ec41470_3400_1_3188 p r)

private theorem ec41470_3400_1_3210 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1716 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1692 ec41470_3400_1_1716) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1692 ec41470_3400_1_1716 Bool.false Bool.false (ec41470_3400_1_3190 p r)

private theorem ec41470_3400_1_3243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_557 p) (ec41470_3400_1_510 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1351 ec41470_3400_1_1346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2719 p r (ec41470_3400_1_2721 p r)

private theorem ec41470_3400_1_3244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1351 ec41470_3400_1_1346) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3243 p r (ec41470_3400_1_537 p)

private theorem ec41470_3400_1_3253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 13235371219353599999999)) ec41470_3400_1_1670) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1670 Bool.false (nat_lit 13235371219353599999999) (ec41470_3400_1_3244 p r)

private theorem ec41470_3400_1_3262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1956 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1675 ec41470_3400_1_1956) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1675 ec41470_3400_1_1956 Bool.false Bool.false (ec41470_3400_1_3253 p r)

private theorem ec41470_3400_1_3302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_211 p) (ec41470_3400_1_150 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1338 ec41470_3400_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2762 p r (ec41470_3400_1_2794 p r)

private theorem ec41470_3400_1_3303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1338 ec41470_3400_1_1312) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3302 p r (ec41470_3400_1_122 p)

private theorem ec41470_3400_1_3310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1641) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1641 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3303 p r)

private theorem ec41470_3400_1_3311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_548 p) (ec41470_3400_1_544 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1404 ec41470_3400_1_1197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2619 p r (ec41470_3400_1_2991 p r)

private theorem ec41470_3400_1_3312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1404 ec41470_3400_1_1197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3311 p r (ec41470_3400_1_858 p)

private theorem ec41470_3400_1_3323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1626) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1626 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3312 p r)

private theorem ec41470_3400_1_3329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1776 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1632 ec41470_3400_1_1776) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1632 ec41470_3400_1_1776 Bool.false Bool.false (ec41470_3400_1_3323 p r)

private theorem ec41470_3400_1_3357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_506 p) (ec41470_3400_1_211 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1313 ec41470_3400_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2808 p r (ec41470_3400_1_2882 p r)

private theorem ec41470_3400_1_3358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1313 ec41470_3400_1_1265) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3357 p r (ec41470_3400_1_976 p)

private theorem ec41470_3400_1_3360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1605) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1605 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3358 p r)

private theorem ec41470_3400_1_3364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1945 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1614 ec41470_3400_1_1945) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1614 ec41470_3400_1_1945 Bool.false Bool.false (ec41470_3400_1_3360 p r)

private theorem ec41470_3400_1_3380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_580 p) (ec41470_3400_1_561 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1294 ec41470_3400_1_1247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2848 p r (ec41470_3400_1_2918 p r)

private theorem ec41470_3400_1_3381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1294 ec41470_3400_1_1247) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3380 p r (ec41470_3400_1_550 p)

private theorem ec41470_3400_1_3386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1592) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1592 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3381 p r)

private theorem ec41470_3400_1_3392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1560 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1598 ec41470_3400_1_1560) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1598 ec41470_3400_1_1560 Bool.false Bool.false (ec41470_3400_1_3386 p r)

private theorem ec41470_3400_1_3397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_720 p) (ec41470_3400_1_694 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1289 ec41470_3400_1_1231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2864 p r (ec41470_3400_1_2948 p r)

private theorem ec41470_3400_1_3398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1289 ec41470_3400_1_1231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3397 p r (ec41470_3400_1_684 p)

private theorem ec41470_3400_1_3403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1579) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1579 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3398 p r)

private theorem ec41470_3400_1_3408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1916 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1583 ec41470_3400_1_1916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1583 ec41470_3400_1_1916 Bool.false Bool.false (ec41470_3400_1_3403 p r)

private theorem ec41470_3400_1_3432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_148 p r) (ec41470_3400_1_48 p r) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1136 ec41470_3400_1_1285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3110 p r (ec41470_3400_1_2856 p r)

private theorem ec41470_3400_1_3433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1136 ec41470_3400_1_1285) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3432 p r (ec41470_3400_1_76 p r)

private theorem ec41470_3400_1_3435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real ec41470_3400_1_58 ec41470_3400_1_503 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1256 ec41470_3400_1_1180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2917 p r (ec41470_3400_1_3023 p r)

private theorem ec41470_3400_1_3436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1256 ec41470_3400_1_1180) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3435 p r (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec41470_3400_1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 22439526399)) ec41470_3400_1_1550) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1550 Bool.false (nat_lit 22439526399) (ec41470_3400_1_3433 p r)

private theorem ec41470_3400_1_3443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 112197631999)) ec41470_3400_1_1552) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1552 Bool.false (nat_lit 112197631999) (ec41470_3400_1_3436 p r)

private theorem ec41470_3400_1_3467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1632 ec41470_3400_1_1776) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3329 p r (ec41470_3400_1_2698 p r)

private theorem ec41470_3400_1_3477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1983 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1959 ec41470_3400_1_1983) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1959 ec41470_3400_1_1983 Bool.false Bool.false (ec41470_3400_1_3467 p r)

private theorem ec41470_3400_1_3478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @Eq Real (ec41470_3400_1_547 p) (ec41470_3400_1_258 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1203 ec41470_3400_1_1172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3048 p r (ec41470_3400_1_3036 p r)

private theorem ec41470_3400_1_3479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1203 ec41470_3400_1_1172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3478 p r (ec41470_3400_1_440 p)

private theorem ec41470_3400_1_3483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 1323537121935359999)) ec41470_3400_1_1525) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1525 Bool.false (nat_lit 1323537121935359999) (ec41470_3400_1_3479 p r)

private theorem ec41470_3400_1_3486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1728 ec41470_3400_1_1693) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2975 p r (ec41470_3400_1_3179 p r)

private theorem ec41470_3400_1_3487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1559 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1530 ec41470_3400_1_1559) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1530 ec41470_3400_1_1559 Bool.false Bool.false (ec41470_3400_1_3483 p r)

private theorem ec41470_3400_1_3493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2010 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1958 ec41470_3400_1_2010) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1958 ec41470_3400_1_2010 Bool.false Bool.false (ec41470_3400_1_3486 p r)

private theorem ec41470_3400_1_3496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), @LT.lt Real Real.instLT ec41470_3400_1_523 ec41470_3400_1_208 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1185 ec41470_3400_1_1134) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3065 p r (ec41470_3400_1_3130 p r)

private theorem ec41470_3400_1_3497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1185 ec41470_3400_1_1134) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3496 p r OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2

private theorem ec41470_3400_1_3501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.mul (Nat.succ (nat_lit 1477853183)) ec41470_3400_1_1511) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2188 p r ec41470_3400_1_1511 Bool.true (nat_lit 1477853183) (ec41470_3400_1_3497 p r)

private theorem ec41470_3400_1_3505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1955 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1513 ec41470_3400_1_1955) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1513 ec41470_3400_1_1955 Bool.true Bool.false (ec41470_3400_1_3501 p r)

private theorem ec41470_3400_1_3507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1720 ec41470_3400_1_1688) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3034 p r (ec41470_3400_1_3199 p r)

private theorem ec41470_3400_1_3514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1692 ec41470_3400_1_1716) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3210 p r (ec41470_3400_1_3099 p r)

private theorem ec41470_3400_1_3536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1680 ec41470_3400_1_1158) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3208 p r (ec41470_3400_1_3165 p r)

private theorem ec41470_3400_1_3539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1991 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1851 ec41470_3400_1_1991) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1851 ec41470_3400_1_1991 Bool.true Bool.true (ec41470_3400_1_3536 p r)

private theorem ec41470_3400_1_3557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1707 ec41470_3400_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3101 p r (ec41470_3400_1_3310 p r)

private theorem ec41470_3400_1_3628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1675 ec41470_3400_1_1956) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3262 p r (ec41470_3400_1_3514 p r)

private theorem ec41470_3400_1_3630 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1598 ec41470_3400_1_1560) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3392 p r (ec41470_3400_1_3443 p r)

private theorem ec41470_3400_1_3642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1530 ec41470_3400_1_1559) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3487 p r (ec41470_3400_1_3440 p r)

private theorem ec41470_3400_1_3643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1614 ec41470_3400_1_1945) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3364 p r (ec41470_3400_1_3557 p r)

private theorem ec41470_3400_1_3648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1513 ec41470_3400_1_1955) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3505 p r (ec41470_3400_1_3507 p r)

private theorem ec41470_3400_1_3652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1757 ec41470_3400_1_1885) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2807 p r (ec41470_3400_1_3642 p r)

private theorem ec41470_3400_1_3661 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1583 ec41470_3400_1_1916) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3408 p r (ec41470_3400_1_3630 p r)

private theorem ec41470_3400_1_3662 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_1998 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1977 ec41470_3400_1_1998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_1977 ec41470_3400_1_1998 Bool.false Bool.false (ec41470_3400_1_3661 p r)

private theorem ec41470_3400_1_3666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1958 ec41470_3400_1_2010) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3493 p r (ec41470_3400_1_3628 p r)

private theorem ec41470_3400_1_3676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1851 ec41470_3400_1_1991) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3539 p r (ec41470_3400_1_3648 p r)

private theorem ec41470_3400_1_3677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2073 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2046 ec41470_3400_1_2073) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2046 ec41470_3400_1_2073 Bool.true Bool.false (ec41470_3400_1_3676 p r)

private theorem ec41470_3400_1_3678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1959 ec41470_3400_1_1983) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3477 p r (ec41470_3400_1_3652 p r)

private theorem ec41470_3400_1_3679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2078 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2065 ec41470_3400_1_2078) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2065 ec41470_3400_1_2078 Bool.false Bool.false (ec41470_3400_1_3678 p r)

private theorem ec41470_3400_1_3707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_1977 ec41470_3400_1_1998) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3662 p r (ec41470_3400_1_3643 p r)

private theorem ec41470_3400_1_3715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2046 ec41470_3400_1_2073) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3677 p r (ec41470_3400_1_3666 p r)

private theorem ec41470_3400_1_3716 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2143 ec41470_3400_1_2151) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2193 p r ec41470_3400_1_2143 ec41470_3400_1_2151 Bool.true Bool.false (ec41470_3400_1_3715 p r)

private theorem ec41470_3400_1_3720 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2065 ec41470_3400_1_2078) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3679 p r (ec41470_3400_1_3707 p r)

private theorem ec41470_3400_1_3730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2143 ec41470_3400_1_2151) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_3716 p r (ec41470_3400_1_3720 p r)

private theorem ec41470_3400_1_3731_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) ec41470_3400_1_2270 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec41470_3400_1_2185 p r) (Nat.add ec41470_3400_1_2254 ec41470_3400_1_2270) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (r : OAI.NumberTheory.ABC.Effective.Fold.Plan p) ↦ ec41470_3400_1_2389 p r (ec41470_3400_1_3730 p r)

end

end Plan
end OAI.NumberTheory.ABC.Effective.Fold
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Plan.ec41470_3400_1_3731_q842_oai
