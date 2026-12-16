-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:32:46.145426+00:00
-- url     : https://prove2.me/submissions/ec62e55d-0f84-4fee-bbe8-ce8e9c98c7bb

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
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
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
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842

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

private theorem ec59007_541_1_369 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_372 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_374 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_375 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_66 ec59007_541_1_313 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313

private theorem ec59007_541_1_379 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_370 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_370

private theorem ec59007_541_1_381 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_370

private theorem ec59007_541_1_382 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_370

private theorem ec59007_541_1_431 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_435 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_438 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_122 ec59007_541_1_394 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394

private theorem ec59007_541_1_440 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_437

private theorem ec59007_541_1_441 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_437

private theorem ec59007_541_1_442 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_437 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_437

private theorem ec59007_541_1_443 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_437

private theorem ec59007_541_1_444 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_437

private theorem ec59007_541_1_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_449 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_67 ec59007_541_1_409 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_452 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_541_1_73 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_455 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_73 ec59007_541_1_410 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410

private theorem ec59007_541_1_458 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409

private theorem ec59007_541_1_462 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_460

private theorem ec59007_541_1_463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_541_1_461 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_461

private theorem ec59007_541_1_464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_460 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_460

private theorem ec59007_541_1_465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_541_1_461

private theorem ec59007_541_1_466 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_541_1_461

private theorem ec59007_541_1_493 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) ec59007_541_1_158 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_541_1_52)) (Nat.mul n ec59007_541_1_158) :=
  ec59007_541_1_443 ec59007_541_1_52 ec59007_541_1_158

private theorem ec59007_541_1_565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_37 ec59007_541_1_240 :=
  ec59007_541_1_369 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375

private theorem ec59007_541_1_589 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_74 ec59007_541_1_308 :=
  ec59007_541_1_435 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438

private theorem ec59007_541_1_592 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_39 ec59007_541_1_358 :=
  ec59007_541_1_453 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455

private theorem ec59007_541_1_593 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_42 ec59007_541_1_239 :=
  ec59007_541_1_449 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450

private theorem ec59007_541_1_594 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 ec59007_541_1_18 ec59007_541_1_160 :=
  ec59007_541_1_369 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565

private theorem ec59007_541_1_613 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 ec59007_541_1_20 ec59007_541_1_125 :=
  ec59007_541_1_449 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593

private theorem ec59007_541_1_614 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_40 ec59007_541_1_242 :=
  ec59007_541_1_435 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589

private theorem ec59007_541_1_616 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 ec59007_541_1_0 ec59007_541_1_163 :=
  ec59007_541_1_453 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592

private theorem ec59007_541_1_624 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 ec59007_541_1_7 ec59007_541_1_140 :=
  ec59007_541_1_435 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614

private theorem ec59007_541_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_541_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_541_1_122 (nat_lit 1)) :=
  ec59007_541_1_439 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624

private theorem ec59007_541_1_726 :
    @LT.lt Real Real.instLT ec59007_541_1_95 ec59007_541_1_58 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_541_1_122 ec59007_541_1_394 (Nat.add ec59007_541_1_349 ec59007_541_1_519) ec59007_541_1_95 ec59007_541_1_58 (Nat.mul (nat_lit 5865) ec59007_541_1_138) (Nat.mul (nat_lit 256) ec59007_541_1_189) (ec59007_541_1_444 ec59007_541_1_52 ec59007_541_1_138 (nat_lit 5865) (ec59007_541_1_431 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_541_1_624)) (ec59007_541_1_443 ec59007_541_1_28 ec59007_541_1_189 (nat_lit 256) (ec59007_541_1_439 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614)) (nat_lit 499) ((by decide +kernel)) (ec59007_541_1_440 ec59007_541_1_349 ec59007_541_1_519 Bool.true Bool.true (ec59007_541_1_441 ec59007_541_1_319 Bool.true (nat_lit 12799) (ec59007_541_1_442 ec59007_541_1_85 ec59007_541_1_57 ec59007_541_1_187 ec59007_541_1_234 (ec59007_541_1_493 (nat_lit 69) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_25 ec59007_541_1_223 (nat_lit 100) (ec59007_541_1_431 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_541_1_73 ec59007_541_1_410 (Nat.add ec59007_541_1_274 ec59007_541_1_293) ec59007_541_1_85 ec59007_541_1_57 (Nat.mul (nat_lit 69) ec59007_541_1_120) (Nat.mul (nat_lit 100) ec59007_541_1_181) (ec59007_541_1_462 ec59007_541_1_52 ec59007_541_1_120 (nat_lit 69) (ec59007_541_1_452 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_464 ec59007_541_1_25 ec59007_541_1_181 (nat_lit 100) (ec59007_541_1_447 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_460 ec59007_541_1_274 ec59007_541_1_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_460 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_162 ec59007_541_1_194 (ec59007_541_1_464 ec59007_541_1_52 ec59007_541_1_124 (nat_lit 69) (ec59007_541_1_447 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_541_1_616)) (ec59007_541_1_462 ec59007_541_1_245 ec59007_541_1_159 (nat_lit 100) (ec59007_541_1_452 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_541_1_460 ec59007_541_1_281 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_460 ec59007_541_1_245 ec59007_541_1_25 ec59007_541_1_156 ec59007_541_1_192 (ec59007_541_1_447 ec59007_541_1_0 ec59007_541_1_245 ec59007_541_1_163 ec59007_541_1_592) (ec59007_541_1_452 ec59007_541_1_39 ec59007_541_1_25 ec59007_541_1_358 ec59007_541_1_455) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_541_1_440 ec59007_541_1_332 ec59007_541_1_422 Bool.true Bool.false (ec59007_541_1_441 ec59007_541_1_309 Bool.true (nat_lit 99) (ec59007_541_1_442 ec59007_541_1_96 ec59007_541_1_62 ec59007_541_1_199 ec59007_541_1_221 (ec59007_541_1_493 (nat_lit 20493) ec59007_541_1_629) (ec59007_541_1_444 ec59007_541_1_26 ec59007_541_1_210 (nat_lit 1280) (ec59007_541_1_431 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_541_1_66 ec59007_541_1_313 (Nat.add ec59007_541_1_294 ec59007_541_1_301) ec59007_541_1_96 ec59007_541_1_62 (Nat.mul (nat_lit 20493) ec59007_541_1_105) (Nat.mul (nat_lit 1280) ec59007_541_1_198) (ec59007_541_1_381 ec59007_541_1_52 ec59007_541_1_105 (nat_lit 20493) (ec59007_541_1_374 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_382 ec59007_541_1_26 ec59007_541_1_198 (nat_lit 1280) (ec59007_541_1_372 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_370 ec59007_541_1_294 ec59007_541_1_301 Bool.true Bool.false (ec59007_541_1_379 ec59007_541_1_279 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_370 ec59007_541_1_96 ec59007_541_1_53 ec59007_541_1_147 ec59007_541_1_197 (ec59007_541_1_382 ec59007_541_1_52 ec59007_541_1_108 (nat_lit 20493) (ec59007_541_1_372 (nat_lit 1) ec59007_541_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_541_1_594)) (ec59007_541_1_381 ec59007_541_1_27 ec59007_541_1_151 (nat_lit 12800) (ec59007_541_1_374 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_541_1_67 ec59007_541_1_409 (Nat.add ec59007_541_1_317 ec59007_541_1_304) ec59007_541_1_96 ec59007_541_1_53 (Nat.mul (nat_lit 20493) ec59007_541_1_157) (Nat.mul (nat_lit 12800) ec59007_541_1_130) (ec59007_541_1_466 ec59007_541_1_52 ec59007_541_1_157 (nat_lit 20493) (ec59007_541_1_448 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_465 ec59007_541_1_27 ec59007_541_1_130 (nat_lit 12800) (ec59007_541_1_458 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_541_1_461 ec59007_541_1_317 ec59007_541_1_304 Bool.true Bool.false (ec59007_541_1_463 ec59007_541_1_298 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_541_1_461 ec59007_541_1_85 ec59007_541_1_254 ec59007_541_1_188 ec59007_541_1_202 (ec59007_541_1_465 ec59007_541_1_52 ec59007_541_1_165 (nat_lit 69) (ec59007_541_1_458 ec59007_541_1_20 ec59007_541_1_52 ec59007_541_1_125 ec59007_541_1_593)) (ec59007_541_1_466 ec59007_541_1_245 ec59007_541_1_176 (nat_lit 100) (ec59007_541_1_448 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_541_1_463 ec59007_541_1_284 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_541_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_541_1_245) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_541_1_27) ec59007_541_1_205 ec59007_541_1_145 (ec59007_541_1_465 ec59007_541_1_245 ec59007_541_1_191 (nat_lit 594) (ec59007_541_1_458 ec59007_541_1_42 ec59007_541_1_245 ec59007_541_1_239 ec59007_541_1_450)) (ec59007_541_1_466 ec59007_541_1_27 ec59007_541_1_126 (nat_lit 256) (ec59007_541_1_448 (nat_lit 1) ec59007_541_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_541_1_613)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_541_1_379 ec59007_541_1_285 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_541_1_27) ec59007_541_1_26 ec59007_541_1_186 ec59007_541_1_184 (ec59007_541_1_382 ec59007_541_1_27 ec59007_541_1_169 (nat_lit 10) (ec59007_541_1_372 ec59007_541_1_18 ec59007_541_1_27 ec59007_541_1_160 ec59007_541_1_565)) (ec59007_541_1_374 ec59007_541_1_37 ec59007_541_1_26 ec59007_541_1_240 ec59007_541_1_375) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_541_1_441 ec59007_541_1_412 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_541_1_437 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_541_1_60 ec59007_541_1_26) ec59007_541_1_28 ec59007_541_1_344 ec59007_541_1_177 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_541_1_437 ec59007_541_1_60 ec59007_541_1_26 ec59007_541_1_232 ec59007_541_1_206 (ec59007_541_1_443 ec59007_541_1_25 ec59007_541_1_220 (nat_lit 10) (ec59007_541_1_439 ec59007_541_1_74 ec59007_541_1_25 ec59007_541_1_308 ec59007_541_1_438)) (ec59007_541_1_439 ec59007_541_1_40 ec59007_541_1_26 ec59007_541_1_242 ec59007_541_1_589)) (ec59007_541_1_431 ec59007_541_1_7 ec59007_541_1_28 ec59007_541_1_140 ec59007_541_1_614) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))))))

private theorem ec59007_1470_1_5 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1470_1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_5 p).1

private theorem ec59007_1470_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_5 p).2.1

private theorem ec59007_1470_1_13 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1470_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_1470_1_21 p)

private theorem ec59007_1470_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_32 p (OAI.NumberTheory.ABC.Effective.Params.H p)

private theorem ec59007_1470_1_44 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_43 p).2.2.2.2

private theorem ec59007_1470_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_25)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_25)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_25)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1470_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_25) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_13 p ec59007_1470_1_25 ((by decide +kernel))

private theorem ec59007_1470_1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_18)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_18)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1470_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_18) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_13 p ec59007_1470_1_18 ((by decide +kernel))).2

private theorem ec59007_1470_1_71 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1470_1_69 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1470_1_69 p))) (ec59007_1470_1_69 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1470_1_69 p)

private theorem ec59007_1470_1_73 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1470_1_68 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1470_1_68 p))) (ec59007_1470_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1470_1_68 p)

private theorem ec59007_1470_1_75 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1470_1_68 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_73 p).1

private theorem ec59007_1470_1_81 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1470_1_63 p) (OAI.NumberTheory.ABC.Effective.Params.H p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1470_1_63 p) (ec59007_1470_1_9 p)

private theorem ec59007_1470_1_83 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_61 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_1470_1_61 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_21 p) → @LE.le Real Real.instLE (ec59007_1470_1_21 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1470_1_61 p) → @LE.le Real Real.instLE (ec59007_1470_1_61 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_61 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (ec59007_1470_1_61 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_21 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1470_1_61 p)))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1470_1_32 p (ec59007_1470_1_61 p)).2.2.2.2.2.2

private theorem ec59007_1470_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1470_1_59 ec59007_1470_1_20) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1470_1_20) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1470_1_20) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1470_1_59 ec59007_1470_1_20 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1470_1_117 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_74 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1470_1_75 p) (ec59007_1470_1_7 p)

private theorem ec59007_1470_1_126 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 ec59007_1470_1_17 ec59007_1470_1_113 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113

private theorem ec59007_1470_1_127 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113

private theorem ec59007_1470_1_130 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_17 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113

private theorem ec59007_1470_1_205 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 ec59007_1470_1_2 ec59007_1470_1_45 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 ec59007_1470_1_2 ec59007_1470_1_91 ec59007_1470_1_45 ec59007_1470_1_126

private theorem ec59007_1470_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)

private theorem ec59007_1470_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)

private theorem ec59007_1470_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20645894409422114784) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20645894409422114784) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20645894409422114784) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)

private theorem ec59007_1470_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_98 (ec59007_1470_1_243 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)

private theorem ec59007_1470_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1470_1_247 p)

private theorem ec59007_1470_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_97 (ec59007_1470_1_242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_97 (ec59007_1470_1_11 p) (ec59007_1470_1_242 p) (ec59007_1470_1_248 p)

private theorem ec59007_1470_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_96 (ec59007_1470_1_241 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_96 ec59007_1470_1_94 (ec59007_1470_1_241 p) (ec59007_1470_1_263 p)

private theorem ec59007_1470_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_10 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_95 (ec59007_1470_1_10 p) (ec59007_1470_1_240 p) (ec59007_1470_1_264 p)

private theorem ec59007_1470_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_95 (ec59007_1470_1_240 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_95 (ec59007_1470_1_10 p) (ec59007_1470_1_240 p) (ec59007_1470_1_264 p)

private theorem ec59007_1470_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_93 (ec59007_1470_1_238 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_93 (ec59007_1470_1_64 p) (ec59007_1470_1_238 p) (ec59007_1470_1_266 p)

private theorem ec59007_1470_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_90 (ec59007_1470_1_235 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_90 (ec59007_1470_1_68 p) (ec59007_1470_1_235 p) (ec59007_1470_1_267 p)

private theorem ec59007_1470_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_37 ec59007_1470_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) (Nat.add ec59007_1470_1_158 ec59007_1470_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_252 p (ec59007_1470_1_68 p) ec59007_1470_1_37 ec59007_1470_1_158 ec59007_1470_1_107 (ec59007_1470_1_246 p ec59007_1470_1_90 (ec59007_1470_1_68 p) (ec59007_1470_1_235 p) (ec59007_1470_1_267 p))

private theorem ec59007_1470_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_80 p) ec59007_1470_1_156 → @Eq Real (ec59007_1470_1_80 p) (ec59007_1470_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_157 ec59007_1470_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (ec59007_1470_1_68 p) (ec59007_1470_1_80 p) ec59007_1470_1_157 ec59007_1470_1_156 (ec59007_1470_1_244 p ec59007_1470_1_90 (ec59007_1470_1_68 p) (ec59007_1470_1_235 p) (ec59007_1470_1_267 p))

private theorem ec59007_1470_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_80 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_88 (ec59007_1470_1_80 p) (ec59007_1470_1_233 p) (ec59007_1470_1_268 p)

private theorem ec59007_1470_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_80 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_88 (ec59007_1470_1_80 p) (ec59007_1470_1_233 p) (ec59007_1470_1_268 p)

private theorem ec59007_1470_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_88 (ec59007_1470_1_233 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_88 (ec59007_1470_1_80 p) (ec59007_1470_1_233 p) (ec59007_1470_1_268 p)

private theorem ec59007_1470_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_11 p) (ec59007_1470_1_64 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_160 ec59007_1470_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (ec59007_1470_1_64 p) (ec59007_1470_1_11 p) ec59007_1470_1_160 ec59007_1470_1_168 (ec59007_1470_1_244 p ec59007_1470_1_93 (ec59007_1470_1_64 p) (ec59007_1470_1_238 p) (ec59007_1470_1_266 p)) (ec59007_1470_1_246 p ec59007_1470_1_97 (ec59007_1470_1_11 p) (ec59007_1470_1_242 p) (ec59007_1470_1_248 p))

private theorem ec59007_1470_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_160 ec59007_1470_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_274 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec59007_1470_1_63 p) (ec59007_1470_1_9 p))

private theorem ec59007_1470_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_10 p) ec59007_1470_1_161 → @LE.le Real Real.instLE (ec59007_1470_1_80 p) (ec59007_1470_1_10 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_155 ec59007_1470_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_251 p (ec59007_1470_1_80 p) (ec59007_1470_1_10 p) ec59007_1470_1_155 ec59007_1470_1_161 (ec59007_1470_1_272 p)

private theorem ec59007_1470_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_86 (ec59007_1470_1_231 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_86 (ec59007_1470_1_69 p) (ec59007_1470_1_231 p) (ec59007_1470_1_273 p)

private theorem ec59007_1470_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_86 (ec59007_1470_1_69 p) (ec59007_1470_1_231 p) (ec59007_1470_1_273 p)

private theorem ec59007_1470_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_86) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_86 (ec59007_1470_1_69 p) (ec59007_1470_1_231 p) (ec59007_1470_1_273 p)

private theorem ec59007_1470_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_196 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_207 ec59007_1470_1_196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_207 ec59007_1470_1_196 Bool.false Bool.false (ec59007_1470_1_275 p)

private theorem ec59007_1470_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_37 ec59007_1470_1_107 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) (Nat.add ec59007_1470_1_154 ec59007_1470_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_252 p (ec59007_1470_1_69 p) ec59007_1470_1_37 ec59007_1470_1_154 ec59007_1470_1_107 (ec59007_1470_1_279 p)

private theorem ec59007_1470_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_78 p) ec59007_1470_1_149 → @Eq Real (ec59007_1470_1_78 p) (ec59007_1470_1_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_153 ec59007_1470_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (ec59007_1470_1_69 p) (ec59007_1470_1_78 p) ec59007_1470_1_153 ec59007_1470_1_149 (ec59007_1470_1_278 p)

private theorem ec59007_1470_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_85 (ec59007_1470_1_228 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_85 (ec59007_1470_1_78 p) (ec59007_1470_1_228 p) (ec59007_1470_1_277 p)

private theorem ec59007_1470_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_78 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_85 (ec59007_1470_1_78 p) (ec59007_1470_1_228 p) (ec59007_1470_1_277 p)

private theorem ec59007_1470_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_78 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_85) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_85 (ec59007_1470_1_78 p) (ec59007_1470_1_228 p) (ec59007_1470_1_277 p)

private theorem ec59007_1470_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_30 p) ec59007_1470_1_147 → @LE.le Real Real.instLE (ec59007_1470_1_78 p) (ec59007_1470_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_150 ec59007_1470_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_251 p (ec59007_1470_1_78 p) (ec59007_1470_1_30 p) ec59007_1470_1_150 ec59007_1470_1_147 (ec59007_1470_1_285 p)

private theorem ec59007_1470_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_82 (ec59007_1470_1_225 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_82 (ec59007_1470_1_30 p) (ec59007_1470_1_225 p) (ec59007_1470_1_283 p)

private theorem ec59007_1470_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_82 (ec59007_1470_1_30 p) (ec59007_1470_1_225 p) (ec59007_1470_1_283 p)

private theorem ec59007_1470_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_30 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_82) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_82 (ec59007_1470_1_30 p) (ec59007_1470_1_225 p) (ec59007_1470_1_283 p)

private theorem ec59007_1470_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1470_1_30 p))) (Nat.mul (nat_lit 10000) ec59007_1470_1_146) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p (ec59007_1470_1_30 p) ec59007_1470_1_146 (nat_lit 10000) (ec59007_1470_1_289 p)

private theorem ec59007_1470_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1470_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_165 ec59007_1470_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec59007_1470_1_10 p)) (ec59007_1470_1_64 p) ec59007_1470_1_165 ec59007_1470_1_159 (ec59007_1470_1_258 p (ec59007_1470_1_10 p) ec59007_1470_1_162 (nat_lit 1000) (ec59007_1470_1_244 p ec59007_1470_1_95 (ec59007_1470_1_10 p) (ec59007_1470_1_240 p) (ec59007_1470_1_264 p))) (ec59007_1470_1_246 p ec59007_1470_1_93 (ec59007_1470_1_64 p) (ec59007_1470_1_238 p) (ec59007_1470_1_266 p))

private theorem ec59007_1470_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_165 ec59007_1470_1_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_291 p (ec59007_1470_1_52 p).2.1

private theorem ec59007_1470_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_79 (ec59007_1470_1_222 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_79 (ec59007_1470_1_76 p) (ec59007_1470_1_222 p) (ec59007_1470_1_287 p)

private theorem ec59007_1470_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_79 (ec59007_1470_1_76 p) (ec59007_1470_1_222 p) (ec59007_1470_1_287 p)

private theorem ec59007_1470_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_79) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_79 (ec59007_1470_1_76 p) (ec59007_1470_1_222 p) (ec59007_1470_1_287 p)

private theorem ec59007_1470_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_76 p) ec59007_1470_1_145 → @Eq Real (ec59007_1470_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1470_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_151 ec59007_1470_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1470_1_30 p)) (ec59007_1470_1_76 p) ec59007_1470_1_151 ec59007_1470_1_145 (ec59007_1470_1_290 p)

private theorem ec59007_1470_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_206 ec59007_1470_1_186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_206 ec59007_1470_1_186 Bool.false Bool.false (ec59007_1470_1_292 p)

private theorem ec59007_1470_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_76 p))) (Nat.mul (nat_lit 65536) ec59007_1470_1_143) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p (ec59007_1470_1_76 p) ec59007_1470_1_143 (nat_lit 65536) (ec59007_1470_1_295 p)

private theorem ec59007_1470_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_34 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_72 (ec59007_1470_1_34 p) (ec59007_1470_1_219 p) (ec59007_1470_1_293 p)

private theorem ec59007_1470_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_72 (ec59007_1470_1_219 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_72 (ec59007_1470_1_34 p) (ec59007_1470_1_219 p) (ec59007_1470_1_293 p)

private theorem ec59007_1470_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_34 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_72 (ec59007_1470_1_34 p) (ec59007_1470_1_219 p) (ec59007_1470_1_293 p)

private theorem ec59007_1470_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1470_1_80 p) (ec59007_1470_1_10 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_155 ec59007_1470_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_276 p (ec59007_1470_1_265 p)

private theorem ec59007_1470_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_155 ec59007_1470_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_302 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1470_1_74 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1470_1_7 p) (ec59007_1470_1_75 p))

private theorem ec59007_1470_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) ec59007_1470_1_183 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_148 ec59007_1470_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_256 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) ec59007_1470_1_148 ec59007_1470_1_183 (ec59007_1470_1_298 p)

private theorem ec59007_1470_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1470_1_34 p))) (Nat.mul (nat_lit 300) ec59007_1470_1_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p (ec59007_1470_1_34 p) ec59007_1470_1_140 (nat_lit 300) (ec59007_1470_1_301 p)

private theorem ec59007_1470_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_65 (ec59007_1470_1_77 p) (ec59007_1470_1_216 p) (ec59007_1470_1_300 p)

private theorem ec59007_1470_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_65 (ec59007_1470_1_216 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_65 (ec59007_1470_1_77 p) (ec59007_1470_1_216 p) (ec59007_1470_1_300 p)

private theorem ec59007_1470_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_65) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_65 (ec59007_1470_1_77 p) (ec59007_1470_1_216 p) (ec59007_1470_1_300 p)

private theorem ec59007_1470_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 4)) ec59007_1470_1_202) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_202 Bool.false (nat_lit 4) (ec59007_1470_1_303 p)

private theorem ec59007_1470_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_77 p) ec59007_1470_1_138 → @Eq Real (ec59007_1470_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1470_1_34 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_144 ec59007_1470_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1470_1_34 p)) (ec59007_1470_1_77 p) ec59007_1470_1_144 ec59007_1470_1_138 (ec59007_1470_1_305 p)

private theorem ec59007_1470_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_77 p))) (Nat.mul (nat_lit 65536) ec59007_1470_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p (ec59007_1470_1_77 p) ec59007_1470_1_139 (nat_lit 65536) (ec59007_1470_1_308 p)

private theorem ec59007_1470_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_60 (ec59007_1470_1_211 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_60 (ec59007_1470_1_67 p) (ec59007_1470_1_211 p) (ec59007_1470_1_307 p)

private theorem ec59007_1470_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_60 (ec59007_1470_1_67 p) (ec59007_1470_1_211 p) (ec59007_1470_1_307 p)

private theorem ec59007_1470_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_60 (ec59007_1470_1_67 p) (ec59007_1470_1_211 p) (ec59007_1470_1_307 p)

private theorem ec59007_1470_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_212 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_204 ec59007_1470_1_212) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_204 ec59007_1470_1_212 Bool.false Bool.true (ec59007_1470_1_309 p)

private theorem ec59007_1470_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) ec59007_1470_1_181 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_141 ec59007_1470_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_256 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) ec59007_1470_1_141 ec59007_1470_1_181 (ec59007_1470_1_311 p)

private theorem ec59007_1470_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1470_1_10 p)) ec59007_1470_1_164 → @Eq Real (ec59007_1470_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1470_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_137 ec59007_1470_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_250 p (ec59007_1470_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1470_1_10 p)) ec59007_1470_1_137 ec59007_1470_1_164 (ec59007_1470_1_314 p)

private theorem ec59007_1470_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_58 (ec59007_1470_1_89 p) (ec59007_1470_1_189 p) (ec59007_1470_1_312 p)

private theorem ec59007_1470_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_58 (ec59007_1470_1_89 p) (ec59007_1470_1_189 p) (ec59007_1470_1_312 p)

private theorem ec59007_1470_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_58 (ec59007_1470_1_189 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_58 (ec59007_1470_1_89 p) (ec59007_1470_1_189 p) (ec59007_1470_1_312 p)

private theorem ec59007_1470_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_80 p) (ec59007_1470_1_68 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_157 ec59007_1470_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_270 p (ec59007_1470_1_271 p)

private theorem ec59007_1470_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_157 ec59007_1470_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_321 p (ec59007_1470_1_73 p).2

private theorem ec59007_1470_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_31 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_56 (ec59007_1470_1_31 p) (ec59007_1470_1_180 p) (ec59007_1470_1_320 p)

private theorem ec59007_1470_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_31 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_56 (ec59007_1470_1_31 p) (ec59007_1470_1_180 p) (ec59007_1470_1_320 p)

private theorem ec59007_1470_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_56 (ec59007_1470_1_180 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_56 (ec59007_1470_1_31 p) (ec59007_1470_1_180 p) (ec59007_1470_1_320 p)

private theorem ec59007_1470_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_38 p (ec59007_1470_1_67 p)) ec59007_1470_1_182 → @Eq Real (ec59007_1470_1_89 p) (ec59007_1470_1_38 p (ec59007_1470_1_67 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_135 ec59007_1470_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_250 p (ec59007_1470_1_89 p) (ec59007_1470_1_38 p (ec59007_1470_1_67 p)) ec59007_1470_1_135 ec59007_1470_1_182 (ec59007_1470_1_319 p)

private theorem ec59007_1470_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 4)) ec59007_1470_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_199 Bool.false (nat_lit 4) (ec59007_1470_1_322 p)

private theorem ec59007_1470_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_1470_1_94 (ec59007_1470_1_34 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_166 ec59007_1470_1_142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_251 p ec59007_1470_1_94 (ec59007_1470_1_34 p) ec59007_1470_1_166 ec59007_1470_1_142 (ec59007_1470_1_244 p ec59007_1470_1_96 ec59007_1470_1_94 (ec59007_1470_1_241 p) (ec59007_1470_1_263 p)) (ec59007_1470_1_299 p)

private theorem ec59007_1470_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_57 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_53 (ec59007_1470_1_57 p) ec59007_1470_1_169 (ec59007_1470_1_325 p)

private theorem ec59007_1470_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_53 ec59007_1470_1_169 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_53 (ec59007_1470_1_57 p) ec59007_1470_1_169 (ec59007_1470_1_325 p)

private theorem ec59007_1470_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (ec59007_1470_1_57 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_53) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_53 (ec59007_1470_1_57 p) ec59007_1470_1_169 (ec59007_1470_1_325 p)

private theorem ec59007_1470_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_67 p) ec59007_1470_1_136 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_31 p) (ec59007_1470_1_67 p)) (Nat.add ec59007_1470_1_133 ec59007_1470_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_252 p (ec59007_1470_1_31 p) (ec59007_1470_1_67 p) ec59007_1470_1_133 ec59007_1470_1_136 (ec59007_1470_1_324 p)

private theorem ec59007_1470_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1470_1_11 p)) ec59007_1470_1_167 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_31 p) (ec59007_1470_1_11 p))) (Nat.add ec59007_1470_1_132 ec59007_1470_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_257 p (ec59007_1470_1_31 p) (ec59007_1470_1_11 p) ec59007_1470_1_132 ec59007_1470_1_167 (ec59007_1470_1_323 p)

private theorem ec59007_1470_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_221 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_201 ec59007_1470_1_221) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_201 ec59007_1470_1_221 Bool.false Bool.false (ec59007_1470_1_327 p)

private theorem ec59007_1470_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_47 ec59007_1470_1_152 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_47 ec59007_1470_1_8 ec59007_1470_1_152 (ec59007_1470_1_330 p)

private theorem ec59007_1470_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_47 ec59007_1470_1_8 ec59007_1470_1_152 (ec59007_1470_1_330 p)

private theorem ec59007_1470_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_47 ec59007_1470_1_8 ec59007_1470_1_152 (ec59007_1470_1_330 p)

private theorem ec59007_1470_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_89 p) ec59007_1470_1_134 → @LT.lt Real Real.instLT (ec59007_1470_1_57 p) (ec59007_1470_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_129 ec59007_1470_1_134) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_256 p (ec59007_1470_1_57 p) (ec59007_1470_1_89 p) ec59007_1470_1_129 ec59007_1470_1_134 (ec59007_1470_1_329 p)

private theorem ec59007_1470_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_166 ec59007_1470_1_142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_328 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_1470_1_91 (ec59007_1470_1_22 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1470_1_17 ec59007_1470_1_113 (Nat.add ec59007_1470_1_51 ec59007_1470_1_62) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1470_1_91 (nat_lit 0) (ec59007_1470_1_29 ec59007_1470_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1470_1_128) (ec59007_1470_1_130 ec59007_1470_1_2 ec59007_1470_1_91 ec59007_1470_1_45 ec59007_1470_1_126) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1470_1_128 ec59007_1470_1_51 ec59007_1470_1_62 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1470_1_128 ec59007_1470_1_41 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1470_1_128 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1470_1_27 (nat_lit 0) ec59007_1470_1_36 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1470_1_128) (ec59007_1470_1_127 (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1470_1_205) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1470_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1470_1_27) ec59007_1470_1_91 ec59007_1470_1_39 ec59007_1470_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1470_1_128 ec59007_1470_1_27 ec59007_1470_1_33 (nat_lit 10000000000) (ec59007_1470_1_130 (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1470_1_205)) (ec59007_1470_1_127 ec59007_1470_1_2 ec59007_1470_1_91 ec59007_1470_1_45 ec59007_1470_1_126) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1470_1_91 ec59007_1470_1_27 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1470_1_84)))))

private theorem ec59007_1470_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1470_1_8) (Nat.mul (nat_lit 256) ec59007_1470_1_121) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_255 p ec59007_1470_1_8 ec59007_1470_1_121 (nat_lit 256) (ec59007_1470_1_336 p)

private theorem ec59007_1470_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_8)) (Nat.mul (nat_lit 10) ec59007_1470_1_122) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p ec59007_1470_1_8 ec59007_1470_1_122 (nat_lit 10) (ec59007_1470_1_337 p)

private theorem ec59007_1470_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_40 ec59007_1470_1_15 ec59007_1470_1_131 (ec59007_1470_1_335 p)

private theorem ec59007_1470_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_40 ec59007_1470_1_131 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_40 ec59007_1470_1_15 ec59007_1470_1_131 (ec59007_1470_1_335 p)

private theorem ec59007_1470_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_40) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_40 ec59007_1470_1_15 ec59007_1470_1_131 (ec59007_1470_1_335 p)

private theorem ec59007_1470_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 64424509439999999)) ec59007_1470_1_197) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_197 Bool.false (nat_lit 64424509439999999) (ec59007_1470_1_339 p)

private theorem ec59007_1470_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_31 p) (ec59007_1470_1_11 p))) (Nat.add ec59007_1470_1_132 ec59007_1470_1_167) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_333 p (ec59007_1470_1_244 p ec59007_1470_1_97 (ec59007_1470_1_11 p) (ec59007_1470_1_242 p) (ec59007_1470_1_248 p))

private theorem ec59007_1470_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_35 ec59007_1470_1_14 ec59007_1470_1_103 (ec59007_1470_1_343 p)

private theorem ec59007_1470_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_35 ec59007_1470_1_14 ec59007_1470_1_103 (ec59007_1470_1_343 p)

private theorem ec59007_1470_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_35 ec59007_1470_1_103 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_35 ec59007_1470_1_14 ec59007_1470_1_103 (ec59007_1470_1_343 p)

private theorem ec59007_1470_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_15 ec59007_1470_1_119 → @Eq Real ec59007_1470_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_123 ec59007_1470_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_8) ec59007_1470_1_15 ec59007_1470_1_123 ec59007_1470_1_119 (ec59007_1470_1_341 p)

private theorem ec59007_1470_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_78 p) (ec59007_1470_1_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_153 ec59007_1470_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_282 p (ec59007_1470_1_284 p)

private theorem ec59007_1470_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (ec59007_1470_1_57 p) ec59007_1470_1_124 → @Eq Real (ec59007_1470_1_57 p) (ec59007_1470_1_38 p (ec59007_1470_1_11 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_192 ec59007_1470_1_124) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (ec59007_1470_1_38 p (ec59007_1470_1_11 p)) (ec59007_1470_1_57 p) ec59007_1470_1_192 ec59007_1470_1_124 (ec59007_1470_1_346 p)

private theorem ec59007_1470_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_153 ec59007_1470_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_351 p (ec59007_1470_1_71 p).2

private theorem ec59007_1470_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_19 ec59007_1470_1_12 ec59007_1470_1_92 (ec59007_1470_1_349 p)

private theorem ec59007_1470_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_19 ec59007_1470_1_12 ec59007_1470_1_92 (ec59007_1470_1_349 p)

private theorem ec59007_1470_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_19 ec59007_1470_1_92 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_19 ec59007_1470_1_12 ec59007_1470_1_92 (ec59007_1470_1_349 p)

private theorem ec59007_1470_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_14)) (Nat.mul (nat_lit 10) ec59007_1470_1_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p ec59007_1470_1_14 ec59007_1470_1_116 (nat_lit 10) (ec59007_1470_1_347 p)

private theorem ec59007_1470_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 ec59007_1470_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p ec59007_1470_1_0 ec59007_1470_1_66 ec59007_1470_1_46 (ec59007_1470_1_356 p)

private theorem ec59007_1470_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 ec59007_1470_1_0) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p ec59007_1470_1_0 ec59007_1470_1_66 ec59007_1470_1_46 (ec59007_1470_1_356 p)

private theorem ec59007_1470_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) ec59007_1470_1_0 ec59007_1470_1_46 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_245 p ec59007_1470_1_0 ec59007_1470_1_66 ec59007_1470_1_46 (ec59007_1470_1_356 p)

private theorem ec59007_1470_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 3276799999)) ec59007_1470_1_194) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_194 Bool.false (nat_lit 3276799999) (ec59007_1470_1_353 p)

private theorem ec59007_1470_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 995) (ec59007_1470_1_10 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_137 ec59007_1470_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_317 p (ec59007_1470_1_255 p (ec59007_1470_1_10 p) ec59007_1470_1_161 (nat_lit 995) (ec59007_1470_1_265 p))

private theorem ec59007_1470_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_15) ec59007_1470_1_118 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1470_1_28 ec59007_1470_1_15)) (Nat.add ec59007_1470_1_120 ec59007_1470_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_257 p ec59007_1470_1_28 ec59007_1470_1_15 ec59007_1470_1_120 ec59007_1470_1_118 (ec59007_1470_1_357 p)

private theorem ec59007_1470_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_137 ec59007_1470_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_362 p (ec59007_1470_1_50 p).2.2.1

private theorem ec59007_1470_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_94 ec59007_1470_1_163 → @Eq Real ec59007_1470_1_94 ec59007_1470_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_111 ec59007_1470_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p ec59007_1470_1_12 ec59007_1470_1_94 ec59007_1470_1_111 ec59007_1470_1_163 (ec59007_1470_1_354 p)

private theorem ec59007_1470_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) ec59007_1470_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1470_1_98 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_246 p (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20645894409422114784)) (ec59007_1470_1_360 p)

private theorem ec59007_1470_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1470_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1470_1_98 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_244 p (nat_lit 1) ec59007_1470_1_27 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20645894409422114784)) (ec59007_1470_1_360 p)

private theorem ec59007_1470_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1470_1_66)) (Nat.mul (nat_lit 594) ec59007_1470_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p ec59007_1470_1_66 ec59007_1470_1_105 (nat_lit 594) (ec59007_1470_1_358 p)

private theorem ec59007_1470_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1470_1_66) (Nat.mul (nat_lit 100) ec59007_1470_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_255 p ec59007_1470_1_66 ec59007_1470_1_104 (nat_lit 100) (ec59007_1470_1_359 p)

private theorem ec59007_1470_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_14 ec59007_1470_1_115 → @Eq Real ec59007_1470_1_14 ec59007_1470_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_105 ec59007_1470_1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p ec59007_1470_1_66 ec59007_1470_1_14 ec59007_1470_1_105 ec59007_1470_1_115 (ec59007_1470_1_358 p)

private theorem ec59007_1470_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_195 ec59007_1470_1_187) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_195 ec59007_1470_1_187 Bool.false Bool.false (ec59007_1470_1_364 p)

private theorem ec59007_1470_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_1470_1_78 p) (ec59007_1470_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_150 ec59007_1470_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_286 p (ec59007_1470_1_288 p)

private theorem ec59007_1470_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_150 ec59007_1470_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_372 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1470_1_70 p) (ec59007_1470_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec59007_1470_1_71 p).1)

private theorem ec59007_1470_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_1470_1_27) (Nat.mul (nat_lit 1048576) ec59007_1470_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_255 p ec59007_1470_1_27 ec59007_1470_1_102 (nat_lit 1048576) (ec59007_1470_1_366 p)

private theorem ec59007_1470_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1470_1_27)) (Nat.mul (nat_lit 69) ec59007_1470_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_258 p ec59007_1470_1_27 ec59007_1470_1_101 (nat_lit 69) (ec59007_1470_1_367 p)

private theorem ec59007_1470_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1470_1_8) ec59007_1470_1_125 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1470_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1470_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_109 ec59007_1470_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_251 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1470_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1470_1_8) ec59007_1470_1_109 ec59007_1470_1_125 (ec59007_1470_1_368 p)

private theorem ec59007_1470_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 3276799999)) ec59007_1470_1_190) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_190 Bool.false (nat_lit 3276799999) (ec59007_1470_1_373 p)

private theorem ec59007_1470_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1470_1_27 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add (nat_lit 0) ec59007_1470_1_102) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_256 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1470_1_27 (nat_lit 0) ec59007_1470_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1470_1_247 p)) (ec59007_1470_1_366 p)

private theorem ec59007_1470_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add (nat_lit 0) ec59007_1470_1_102) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_378 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_1470_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1470_1_66) ec59007_1470_1_110 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1470_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1470_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_108 ec59007_1470_1_110) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_256 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1470_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1470_1_66) ec59007_1470_1_108 ec59007_1470_1_110 (ec59007_1470_1_375 p)

private theorem ec59007_1470_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 1472539603757957119)) ec59007_1470_1_106) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_106 Bool.true (nat_lit 1472539603757957119) (ec59007_1470_1_379 p)

private theorem ec59007_1470_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_193 ec59007_1470_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_193 ec59007_1470_1_224 Bool.false Bool.true (ec59007_1470_1_377 p)

private theorem ec59007_1470_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1470_1_94 ec59007_1470_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_111 ec59007_1470_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_365 p (ec59007_1470_1_246 p ec59007_1470_1_96 ec59007_1470_1_94 (ec59007_1470_1_241 p) (ec59007_1470_1_263 p))

private theorem ec59007_1470_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_111 ec59007_1470_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_383 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_1470_1_91 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_1470_1_84)

private theorem ec59007_1470_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec59007_1470_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_151 ec59007_1470_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_296 p (ec59007_1470_1_294 p)

private theorem ec59007_1470_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_151 ec59007_1470_1_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_385 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1470_1_16 p) ec59007_1470_1_24 ((by decide +kernel))).2.2.1

private theorem ec59007_1470_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 64424509439999999)) ec59007_1470_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_184 Bool.false (nat_lit 64424509439999999) (ec59007_1470_1_384 p)

private theorem ec59007_1470_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 327679)) ec59007_1470_1_188) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_188 Bool.false (nat_lit 327679) (ec59007_1470_1_386 p)

private theorem ec59007_1470_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_220 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_191 ec59007_1470_1_220) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_191 ec59007_1470_1_220 Bool.false Bool.false (ec59007_1470_1_388 p)

private theorem ec59007_1470_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_77 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec59007_1470_1_34 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_144 ec59007_1470_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_310 p (ec59007_1470_1_306 p)

private theorem ec59007_1470_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_144 ec59007_1470_1_138) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_390 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1470_1_22 p) ec59007_1470_1_23 ((by decide +kernel))).2.2.1

private theorem ec59007_1470_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 214748364799999)) ec59007_1470_1_185) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_185 Bool.false (nat_lit 214748364799999) (ec59007_1470_1_391 p)

private theorem ec59007_1470_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) (Nat.add ec59007_1470_1_158 ec59007_1470_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_269 p (ec59007_1470_1_374 p)

private theorem ec59007_1470_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_207 ec59007_1470_1_196) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_280 p (ec59007_1470_1_361 p)

private theorem ec59007_1470_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_31 p) (ec59007_1470_1_67 p)) (Nat.add ec59007_1470_1_133 ec59007_1470_1_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_332 p (ec59007_1470_1_313 p)

private theorem ec59007_1470_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) (Nat.add ec59007_1470_1_154 ec59007_1470_1_107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_281 p (ec59007_1470_1_374 p)

private theorem ec59007_1470_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_1470_1_57 p) (ec59007_1470_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_129 ec59007_1470_1_134) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_338 p (ec59007_1470_1_318 p)

private theorem ec59007_1470_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_57 p) (ec59007_1470_1_38 p (ec59007_1470_1_11 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_192 ec59007_1470_1_124) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_352 p (ec59007_1470_1_331 p)

private theorem ec59007_1470_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1470_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1470_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_123 ec59007_1470_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_350 p (ec59007_1470_1_344 p)

private theorem ec59007_1470_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_123 ec59007_1470_1_119) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_399 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec59007_1470_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 64424509439999999)) ec59007_1470_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_177 Bool.false (nat_lit 64424509439999999) (ec59007_1470_1_400 p)

private theorem ec59007_1470_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1470_1_28 ec59007_1470_1_15)) (Nat.add ec59007_1470_1_120 ec59007_1470_1_118) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_363 p (ec59007_1470_1_342 p)

private theorem ec59007_1470_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_218 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_178 ec59007_1470_1_218) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_178 ec59007_1470_1_218 Bool.false Bool.false (ec59007_1470_1_401 p)

private theorem ec59007_1470_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1470_1_247 p) ec59007_1470_1_12 ec59007_1470_1_112 → @Eq Real ec59007_1470_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1470_1_28 ec59007_1470_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_175 ec59007_1470_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1470_1_28 ec59007_1470_1_15) ec59007_1470_1_12 ec59007_1470_1_175 ec59007_1470_1_112 (ec59007_1470_1_402 p)

private theorem ec59007_1470_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1470_1_14 ec59007_1470_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_105 ec59007_1470_1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_370 p (ec59007_1470_1_348 p)

private theorem ec59007_1470_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_105 ec59007_1470_1_115) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_405 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_1470_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1470_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1470_1_8) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_109 ec59007_1470_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_376 p (ec59007_1470_1_340 p)

private theorem ec59007_1470_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_109 ec59007_1470_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_407 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec59007_1470_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 644245094399999999)) ec59007_1470_1_171) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_171 Bool.false (nat_lit 644245094399999999) (ec59007_1470_1_406 p)

private theorem ec59007_1470_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 2516582399999999)) ec59007_1470_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_174 Bool.false (nat_lit 2516582399999999) (ec59007_1470_1_408 p)

private theorem ec59007_1470_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_206 ec59007_1470_1_186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_297 p (ec59007_1470_1_392 p)

private theorem ec59007_1470_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_176 ec59007_1470_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_176 ec59007_1470_1_198 Bool.false Bool.false (ec59007_1470_1_410 p)

private theorem ec59007_1470_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_68 p) ec59007_1470_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_148 ec59007_1470_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_304 p (ec59007_1470_1_393 p)

private theorem ec59007_1470_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_148 ec59007_1470_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_413 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1470_1_68 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1470_1_16 p) ec59007_1470_1_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec59007_1470_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 4)) ec59007_1470_1_213) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_213 Bool.true (nat_lit 4) (ec59007_1470_1_414 p)

private theorem ec59007_1470_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_1470_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_1470_1_66) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_108 ec59007_1470_1_110) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_380 p (ec59007_1470_1_369 p)

private theorem ec59007_1470_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_108 ec59007_1470_1_110) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_416 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_1470_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 21390950399999999)) ec59007_1470_1_170) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_170 Bool.true (nat_lit 21390950399999999) (ec59007_1470_1_417 p)

private theorem ec59007_1470_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_214 ec59007_1470_1_227) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_214 ec59007_1470_1_227 Bool.true Bool.false (ec59007_1470_1_415 p)

private theorem ec59007_1470_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_172 ec59007_1470_1_223) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_172 ec59007_1470_1_223 Bool.true Bool.false (ec59007_1470_1_418 p)

private theorem ec59007_1470_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_195 ec59007_1470_1_187) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_371 p (ec59007_1470_1_387 p)

private theorem ec59007_1470_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_1470_1_77 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_1470_1_69 p) ec59007_1470_1_37) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_141 ec59007_1470_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_316 p (ec59007_1470_1_396 p)

private theorem ec59007_1470_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_141 ec59007_1470_1_181) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_422 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_1470_1_69 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1470_1_22 p) ec59007_1470_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec59007_1470_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_1470_1_89 p) (ec59007_1470_1_38 p (ec59007_1470_1_67 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_135 ec59007_1470_1_182) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_326 p (ec59007_1470_1_395 p)

private theorem ec59007_1470_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 3276799999)) ec59007_1470_1_210) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_210 Bool.true (nat_lit 3276799999) (ec59007_1470_1_423 p)

private theorem ec59007_1470_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_201 ec59007_1470_1_221) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_334 p (ec59007_1470_1_411 p)

private theorem ec59007_1470_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_1470_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1470_1_28 ec59007_1470_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_175 ec59007_1470_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_404 p (ec59007_1470_1_355 p)

private theorem ec59007_1470_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_175 ec59007_1470_1_112) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_427 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec59007_1470_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_230 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_232 ec59007_1470_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_232 ec59007_1470_1_230 Bool.false Bool.false (ec59007_1470_1_426 p)

private theorem ec59007_1470_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.mul (Nat.succ (nat_lit 64424509439999999)) ec59007_1470_1_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_254 p ec59007_1470_1_200 Bool.false (nat_lit 64424509439999999) (ec59007_1470_1_428 p)

private theorem ec59007_1470_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_176 ec59007_1470_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_412 p (ec59007_1470_1_345 p)

private theorem ec59007_1470_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_173 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_203 ec59007_1470_1_173) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_203 ec59007_1470_1_173 Bool.false Bool.false (ec59007_1470_1_430 p)

private theorem ec59007_1470_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_204 ec59007_1470_1_212) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_315 p (ec59007_1470_1_425 p)

private theorem ec59007_1470_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_191 ec59007_1470_1_220) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_389 p (ec59007_1470_1_421 p)

private theorem ec59007_1470_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_172 ec59007_1470_1_223) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_420 p (ec59007_1470_1_394 p)

private theorem ec59007_1470_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_193 ec59007_1470_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_382 p (ec59007_1470_1_433 p)

private theorem ec59007_1470_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_237 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_234 ec59007_1470_1_237) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_234 ec59007_1470_1_237 Bool.true Bool.true (ec59007_1470_1_436 p)

private theorem ec59007_1470_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_178 ec59007_1470_1_218) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_403 p (ec59007_1470_1_431 p)

private theorem ec59007_1470_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_203 ec59007_1470_1_173) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_432 p (ec59007_1470_1_409 p)

private theorem ec59007_1470_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_217 ec59007_1470_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_217 ec59007_1470_1_226 Bool.false Bool.false (ec59007_1470_1_439 p)

private theorem ec59007_1470_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_232 ec59007_1470_1_230) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_429 p (ec59007_1470_1_434 p)

private theorem ec59007_1470_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_217 ec59007_1470_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_440 p (ec59007_1470_1_438 p)

private theorem ec59007_1470_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) ec59007_1470_1_260 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1470_1_247 p) (Nat.add ec59007_1470_1_239 ec59007_1470_1_260) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1470_1_249 p ec59007_1470_1_239 ec59007_1470_1_260 Bool.false Bool.true (ec59007_1470_1_442 p)

private theorem ec59007_1470_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p)) → @LT.lt Real Real.instLT (ec59007_1470_1_55 p) (ec59007_1470_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec59007_1470_1_87 p) (ec59007_1470_1_55 p) h

private theorem ec59007_1470_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_87 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_55 p) (ec59007_1470_1_87 p) ((ec59007_1470_1_44 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.T p)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_63 p) (OAI.NumberTheory.ABC.Effective.Params.H p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1470_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 500))).1 (ec59007_1470_1_81 p))) (ec59007_1470_1_444 p h)

private theorem ec59007_1470_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_1470_1_21 p) (OAI.NumberTheory.ABC.Effective.Params.H p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p))) ↦ (ec59007_1470_1_43 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1470_1_21 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1470_1_21 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1470_1_87 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1470_1_21 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_61 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1470_1_87 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec59007_1470_1_83 p).1 ((ec59007_1470_1_50 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1470_1_117 p)))) (ec59007_1470_1_445 p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1470_1_63 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec59007_1470_1_52 p).1 (ec59007_1470_1_117 p)) (ec59007_1470_1_81 p))

private theorem ec59007_1470_1_447_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec59007_1470_1_87 p) (ec59007_1470_1_55 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 20645894409422114784) ec59007_1470_1_98 (ec59007_1470_1_243 p) (Nat.add ec59007_1470_1_261 ec59007_1470_1_262) (ec59007_1470_1_249 p ec59007_1470_1_261 ec59007_1470_1_262 Bool.true Bool.true (ec59007_1470_1_249 p ec59007_1470_1_236 ec59007_1470_1_259 Bool.true Bool.false (ec59007_1470_1_249 p ec59007_1470_1_208 ec59007_1470_1_229 Bool.true Bool.true (ec59007_1470_1_249 p ec59007_1470_1_179 ec59007_1470_1_114 Bool.true Bool.true (ec59007_1470_1_397 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec59007_1470_1_55 p) (ec59007_1470_1_87 p) (ec59007_1470_1_444 p h) (ec59007_1470_1_446 p h))) (ec59007_1470_1_381 p)) (ec59007_1470_1_435 p)) (ec59007_1470_1_441 p)) (ec59007_1470_1_443 p (ec59007_1470_1_437 p (ec59007_1470_1_419 p (ec59007_1470_1_249 p ec59007_1470_1_209 ec59007_1470_1_215 Bool.false Bool.false (ec59007_1470_1_424 p ((ec59007_1470_1_83 p).2.2.2.2.1 (ec59007_1470_1_445 p h))) (ec59007_1470_1_398 p ((ec59007_1470_1_44 p).2.2.2.2.2.2.1 (ec59007_1470_1_446 p h)))))))) ((by decide +kernel))

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1470_1_447_q842_oai
