-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:34:30.983902+00:00
-- url     : https://prove2.me/submissions/48e95d3c-d218-4149-82ea-bd9db1b2a9d1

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
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_c9.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_full_q842
import Theorems.hex_7b.hex_dc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_mul_q842
import Theorems.hex_e5.hex_45.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_q842
import Theorems.hex_7a.hex_15.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLE_q842
import Theorems.hex_b3.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofLT_q842
import Theorems.hex_65.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleM_q842
import Theorems.hex_5c.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_scaleP_q842
import Theorems.hex_a4.hex_f8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_sum_q842
import Theorems.hex_52.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_tail_q842
import Theorems.hex_d2.hex_e7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroM_q842
import Theorems.hex_af.hex_69.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_zeroP_q842
import Theorems.hex_a4.hex_02.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqGe_q842
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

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

private theorem ec59007_1512_1_32 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_1512_1_50 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_32 p).1

private theorem ec59007_1512_1_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec59007_1512_1_74 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_1512_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_1512_1_103 p)

private theorem ec59007_1512_1_233 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 s ec59007_1512_1_156 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_1512_1_156

private theorem ec59007_1512_1_245 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_1512_1_156

private theorem ec59007_1512_1_253 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_1512_1_156

private theorem ec59007_1512_1_254 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_156 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_1512_1_156

private theorem ec59007_1512_1_255 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_1512_1_156) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_1512_1_156 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_1512_1_156

private theorem ec59007_1512_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_91 p) ec59007_1512_1_96) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_1512_1_91 p) ec59007_1512_1_96 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

private theorem ec59007_1512_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_109)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_109 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_55 p ec59007_1512_1_102 ((by decide +kernel))).2.2.1

private theorem ec59007_1512_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_1512_1_103 p) → @LE.le Real Real.instLE (ec59007_1512_1_103 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_165 p ec59007_1512_1_102 ((by decide +kernel))).2

private theorem ec59007_1512_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_1512_1_103 p) ec59007_1512_1_102)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_1512_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_103 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_421 p).2.1

private theorem ec59007_1512_1_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_1512_1_501 p)

private theorem ec59007_1512_1_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_1512_1_501 p))) (ec59007_1512_1_501 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).2

private theorem ec59007_1512_1_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_1512_1_501 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_1512_1_513 p).1

private theorem ec59007_1512_1_585 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_1512_1_468 ec59007_1512_1_75) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_1512_1_75) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_1512_1_75) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_1512_1_468 ec59007_1512_1_75 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_1512_1_691 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_174 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611

private theorem ec59007_1512_1_692 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_174 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611

private theorem ec59007_1512_1_693 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 ec59007_1512_1_174 ec59007_1512_1_611 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611

private theorem ec59007_1512_1_699 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611

private theorem ec59007_1512_1_709 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_695 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_695 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_695

private theorem ec59007_1512_1_711 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_695

private theorem ec59007_1512_1_712 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_695 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_695

private theorem ec59007_1512_1_714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_106 (ec59007_1512_1_639 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_728 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_106 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p)

private theorem ec59007_1512_1_736 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 ec59007_1512_1_111 ec59007_1512_1_667 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667

private theorem ec59007_1512_1_739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667

private theorem ec59007_1512_1_742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_111 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667

private theorem ec59007_1512_1_746 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_740

private theorem ec59007_1512_1_751 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_740 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_740

private theorem ec59007_1512_1_800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_1512_1_515 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_1512_1_515 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec59007_1512_1_50 p) (ec59007_1512_1_526 p)

private theorem ec59007_1512_1_806 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735

private theorem ec59007_1512_1_809 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735

private theorem ec59007_1512_1_812 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_236 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735

private theorem ec59007_1512_1_814 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 ec59007_1512_1_236 ec59007_1512_1_735 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735

private theorem ec59007_1512_1_821 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_808

private theorem ec59007_1512_1_825 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_808

private theorem ec59007_1512_1_827 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_808

private theorem ec59007_1512_1_828 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_808

private theorem ec59007_1512_1_830 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_808

private theorem ec59007_1512_1_832 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_180 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765

private theorem ec59007_1512_1_836 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763

private theorem ec59007_1512_1_839 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_146 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763

private theorem ec59007_1512_1_844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_180 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765

private theorem ec59007_1512_1_845 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765

private theorem ec59007_1512_1_846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 ec59007_1512_1_146 ec59007_1512_1_763 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763

private theorem ec59007_1512_1_851 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 ec59007_1512_1_180 ec59007_1512_1_765 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765

private theorem ec59007_1512_1_853 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763

private theorem ec59007_1512_1_854 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_850 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_850

private theorem ec59007_1512_1_857 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_838 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_838

private theorem ec59007_1512_1_858 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_838

private theorem ec59007_1512_1_859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_850 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_850

private theorem ec59007_1512_1_861 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_838 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_838 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_838

private theorem ec59007_1512_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_113 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_873 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_113 ec59007_1512_1_789 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789

private theorem ec59007_1512_1_896 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_164 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)

private theorem ec59007_1512_1_900 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) ec59007_1512_1_164 (ec59007_1512_1_803 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)

private theorem ec59007_1512_1_902 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)

private theorem ec59007_1512_1_906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_164 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p)

private theorem ec59007_1512_1_912 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_907 p)

private theorem ec59007_1512_1_913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_907 p)

private theorem ec59007_1512_1_914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_907 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_907 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_907 p)

private theorem ec59007_1512_1_1008 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_133) ec59007_1512_1_299 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_1512_1_133)) (Nat.mul n ec59007_1512_1_299) :=
  ec59007_1512_1_821 ec59007_1512_1_133 ec59007_1512_1_299

private theorem ec59007_1512_1_1015 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 d t :=
  ec59007_1512_1_253 ec59007_1512_1_921

private theorem ec59007_1512_1_1016 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_156 d) :=
  ec59007_1512_1_245 ec59007_1512_1_921

private theorem ec59007_1512_1_1017 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 ec59007_1512_1_156 ec59007_1512_1_921 :=
  ec59007_1512_1_233 ec59007_1512_1_921

private theorem ec59007_1512_1_1019 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_156 d) :=
  ec59007_1512_1_254 ec59007_1512_1_921

private theorem ec59007_1512_1_1029 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_1013 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_1013 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_1512_1_1013

private theorem ec59007_1512_1_1039 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_1013 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_1512_1_1013 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_1013

private theorem ec59007_1512_1_1043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_253 (ec59007_1512_1_954 p)

private theorem ec59007_1512_1_1052 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_156 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_254 (ec59007_1512_1_954 p)

private theorem ec59007_1512_1_1054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) ec59007_1512_1_156 (ec59007_1512_1_954 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_233 (ec59007_1512_1_954 p)

private theorem ec59007_1512_1_1057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_156 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_245 (ec59007_1512_1_954 p)

private theorem ec59007_1512_1_1060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1044 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_1044 p)

private theorem ec59007_1512_1_1061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1044 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_1044 p)

private theorem ec59007_1512_1_1198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)

private theorem ec59007_1512_1_1199 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) ec59007_1512_1_250 (ec59007_1512_1_1122 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)

private theorem ec59007_1512_1_1200 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_250 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)

private theorem ec59007_1512_1_1201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_250 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)

private theorem ec59007_1512_1_1206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1202 p)

private theorem ec59007_1512_1_1208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1202 p)

private theorem ec59007_1512_1_1209 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_1202 p)

private theorem ec59007_1512_1_1211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_1512_1_1202 p)

private theorem ec59007_1512_1_1217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_1202 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_1202 p)

private theorem ec59007_1512_1_1331 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 ec59007_1512_1_108 ec59007_1512_1_482 :=
  ec59007_1512_1_699 ec59007_1512_1_108 ec59007_1512_1_66 ec59007_1512_1_482 ec59007_1512_1_693

private theorem ec59007_1512_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_34 (ec59007_1512_1_556 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p)

private theorem ec59007_1512_1_1409 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 ec59007_1512_1_48 ec59007_1512_1_301 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 ec59007_1512_1_48 ec59007_1512_1_488 ec59007_1512_1_301 ec59007_1512_1_736

private theorem ec59007_1512_1_1518 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 ec59007_1512_1_152 ec59007_1512_1_610 :=
  ec59007_1512_1_806 ec59007_1512_1_152 ec59007_1512_1_52 ec59007_1512_1_610 ec59007_1512_1_814

private theorem ec59007_1512_1_1536 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 ec59007_1512_1_86 ec59007_1512_1_675 :=
  ec59007_1512_1_845 ec59007_1512_1_86 ec59007_1512_1_61 ec59007_1512_1_675 ec59007_1512_1_851

private theorem ec59007_1512_1_1537 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 ec59007_1512_1_88 ec59007_1512_1_672 :=
  ec59007_1512_1_853 ec59007_1512_1_88 ec59007_1512_1_66 ec59007_1512_1_672 ec59007_1512_1_846

private theorem ec59007_1512_1_1564 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 ec59007_1512_1_25 ec59007_1512_1_283 :=
  ec59007_1512_1_699 ec59007_1512_1_25 ec59007_1512_1_52 ec59007_1512_1_283 ec59007_1512_1_1331

private theorem ec59007_1512_1_1565 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_327 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873

private theorem ec59007_1512_1_1590 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) ec59007_1512_1_80 (ec59007_1512_1_697 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_902 p ec59007_1512_1_80 (ec59007_1512_1_155 p) (ec59007_1512_1_697 p) (ec59007_1512_1_900 p)

private theorem ec59007_1512_1_1725 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 ec59007_1512_1_70 ec59007_1512_1_481 :=
  ec59007_1512_1_1015 ec59007_1512_1_70 ec59007_1512_1_679 ec59007_1512_1_481 ec59007_1512_1_1017

private theorem ec59007_1512_1_1760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_543 p) (ec59007_1512_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_501 p) (ec59007_1512_1_543 p) (ec59007_1512_1_386 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_1512_1_543 p) (ec59007_1512_1_501 p) (ec59007_1512_1_523 p))) (ec59007_1512_1_800 p)

private theorem ec59007_1512_1_1766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) ec59007_1512_1_70 (ec59007_1512_1_507 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1043 p ec59007_1512_1_70 ec59007_1512_1_679 (ec59007_1512_1_507 p) (ec59007_1512_1_1054 p)

private theorem ec59007_1512_1_1813 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 ec59007_1512_1_97 ec59007_1512_1_478 :=
  ec59007_1512_1_806 ec59007_1512_1_97 ec59007_1512_1_61 ec59007_1512_1_478 ec59007_1512_1_1518

private theorem ec59007_1512_1_1846 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 ec59007_1512_1_37 ec59007_1512_1_293 :=
  ec59007_1512_1_853 ec59007_1512_1_37 ec59007_1512_1_488 ec59007_1512_1_293 ec59007_1512_1_1537

private theorem ec59007_1512_1_1848 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 ec59007_1512_1_20 ec59007_1512_1_300 :=
  ec59007_1512_1_845 ec59007_1512_1_20 ec59007_1512_1_488 ec59007_1512_1_300 ec59007_1512_1_1536

private theorem ec59007_1512_1_1875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) ec59007_1512_1_182 ec59007_1512_1_786 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1198 p ec59007_1512_1_182 (ec59007_1512_1_529 p) ec59007_1512_1_786 (ec59007_1512_1_1199 p)

private theorem ec59007_1512_1_1880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) ec59007_1512_1_19 ec59007_1512_1_331 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_902 p ec59007_1512_1_19 (ec59007_1512_1_529 p) ec59007_1512_1_331 (ec59007_1512_1_1590 p)

private theorem ec59007_1512_1_1908 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 ec59007_1512_1_921 ec59007_1512_1_5 ec59007_1512_1_324 :=
  ec59007_1512_1_1015 ec59007_1512_1_5 ec59007_1512_1_54 ec59007_1512_1_324 ec59007_1512_1_1725

private theorem ec59007_1512_1_1915 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 ec59007_1512_1_42 ec59007_1512_1_284 :=
  ec59007_1512_1_806 ec59007_1512_1_42 ec59007_1512_1_54 ec59007_1512_1_284 ec59007_1512_1_1813

private theorem ec59007_1512_1_1924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_1512_1_156 (ec59007_1512_1_954 p) ec59007_1512_1_5 ec59007_1512_1_324 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1043 p ec59007_1512_1_5 (ec59007_1512_1_155 p) ec59007_1512_1_324 (ec59007_1512_1_1766 p)

private theorem ec59007_1512_1_1959 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_236 (nat_lit 1)) :=
  ec59007_1512_1_812 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_1512_1_1915

private theorem ec59007_1512_1_1985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) ec59007_1512_1_71 ec59007_1512_1_528 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1198 p ec59007_1512_1_71 ec59007_1512_1_488 ec59007_1512_1_528 (ec59007_1512_1_1875 p)

private theorem ec59007_1512_1_2048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) ec59007_1512_1_47 ec59007_1512_1_315 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1198 p ec59007_1512_1_47 ec59007_1512_1_191 ec59007_1512_1_315 (ec59007_1512_1_1985 p)

private theorem ec59007_1512_1_2073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p)) ec59007_1512_1_133 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_250 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1201 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_1512_1_2048 p)

private theorem ec59007_1512_1_2187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_497 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 24) ec59007_1512_1_106 (ec59007_1512_1_639 p) (Nat.add ec59007_1512_1_395 ec59007_1512_1_476) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_497 p) (nat_lit 0) (ec59007_1512_1_121 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_720 p)) (ec59007_1512_1_726 p (nat_lit 1) (ec59007_1512_1_497 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_1377 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_720 p) ec59007_1512_1_395 ec59007_1512_1_476 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_720 p) ec59007_1512_1_287 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_720 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_59 p) (nat_lit 0) ec59007_1512_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_720 p)) (ec59007_1512_1_728 p ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p)) (ec59007_1512_1_1760 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_720 p) (ec59007_1512_1_138 p) (ec59007_1512_1_497 p) ec59007_1512_1_329 ec59007_1512_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_1512_1_720 p) (ec59007_1512_1_59 p) ec59007_1512_1_230 (nat_lit 5) (ec59007_1512_1_726 p ec59007_1512_1_34 (ec59007_1512_1_59 p) (ec59007_1512_1_556 p) (ec59007_1512_1_714 p))) (ec59007_1512_1_728 p (nat_lit 1) (ec59007_1512_1_497 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec59007_1512_1_1377 p)) (ec59007_1512_1_388 p)))

private theorem ec59007_1512_1_2228 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_1512_1_113 ec59007_1512_1_789 (Nat.add ec59007_1512_1_338 ec59007_1512_1_474) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (nat_lit 0) (ec59007_1512_1_118 ec59007_1512_1_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_1512_1_864) (ec59007_1512_1_871 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_864 ec59007_1512_1_338 ec59007_1512_1_474 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_864 ec59007_1512_1_235 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_864 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_175 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_1512_1_864) (ec59007_1512_1_863 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_1512_1_133) ec59007_1512_1_665 ec59007_1512_1_251 ec59007_1512_1_216 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_1512_1_864 ec59007_1512_1_133 ec59007_1512_1_158 (nat_lit 10000000000) (ec59007_1512_1_871 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_1512_1_1565)) (ec59007_1512_1_863 ec59007_1512_1_15 ec59007_1512_1_665 ec59007_1512_1_327 ec59007_1512_1_873) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_1512_1_665 ec59007_1512_1_133 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_1512_1_585)))

private theorem ec59007_1512_1_2248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_1512_1_103 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_665 (ec59007_1512_1_103 p) ec59007_1512_1_2228 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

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

private theorem ec59007_1512_1_2264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_2258 p c i)

private theorem ec59007_1512_1_2378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_866 (ec59007_1512_1_2224 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_866 (ec59007_1512_1_163 p) (ec59007_1512_1_2224 p c i) (ec59007_1512_1_2256 p c i)

private theorem ec59007_1512_1_2389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_841 (ec59007_1512_1_2216 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_841 (ec59007_1512_1_531 p) (ec59007_1512_1_2216 p c i) (ec59007_1512_1_2378 p c i)

private theorem ec59007_1512_1_2398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_808 (Nat.add ec59007_1512_1_635 ec59007_1512_1_1148) (Bool.or Bool.true Bool.true) :=
  ec59007_1512_1_825 ec59007_1512_1_635 ec59007_1512_1_1148 Bool.true Bool.true (ec59007_1512_1_830 ec59007_1512_1_612 Bool.true (nat_lit 12799) (ec59007_1512_1_827 ec59007_1512_1_207 ec59007_1512_1_122 ec59007_1512_1_361 ec59007_1512_1_430 (ec59007_1512_1_1008 (nat_lit 69) ec59007_1512_1_1959) (ec59007_1512_1_828 ec59007_1512_1_61 ec59007_1512_1_402 (nat_lit 100) (ec59007_1512_1_809 ec59007_1512_1_97 ec59007_1512_1_61 ec59007_1512_1_478 ec59007_1512_1_1518)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_1512_1_180 ec59007_1512_1_765 (Nat.add ec59007_1512_1_539 ec59007_1512_1_580) ec59007_1512_1_207 ec59007_1512_1_122 (Nat.mul (nat_lit 69) ec59007_1512_1_221) (Nat.mul (nat_lit 100) ec59007_1512_1_373) (ec59007_1512_1_854 ec59007_1512_1_133 ec59007_1512_1_221 (nat_lit 69) (ec59007_1512_1_844 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_1512_1_1848)) (ec59007_1512_1_859 ec59007_1512_1_61 ec59007_1512_1_373 (nat_lit 100) (ec59007_1512_1_832 ec59007_1512_1_86 ec59007_1512_1_61 ec59007_1512_1_675 ec59007_1512_1_851)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_850 ec59007_1512_1_539 ec59007_1512_1_580 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_850 ec59007_1512_1_207 ec59007_1512_1_519 ec59007_1512_1_326 ec59007_1512_1_372 (ec59007_1512_1_859 ec59007_1512_1_133 ec59007_1512_1_244 (nat_lit 69) (ec59007_1512_1_832 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_1512_1_1848)) (ec59007_1512_1_854 ec59007_1512_1_488 ec59007_1512_1_282 (nat_lit 100) (ec59007_1512_1_844 ec59007_1512_1_20 ec59007_1512_1_488 ec59007_1512_1_300 ec59007_1512_1_1536)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_850 ec59007_1512_1_542 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_850 ec59007_1512_1_488 ec59007_1512_1_61 ec59007_1512_1_307 ec59007_1512_1_369 (ec59007_1512_1_832 ec59007_1512_1_20 ec59007_1512_1_488 ec59007_1512_1_300 ec59007_1512_1_1536) (ec59007_1512_1_844 ec59007_1512_1_86 ec59007_1512_1_61 ec59007_1512_1_675 ec59007_1512_1_851) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_1512_1_825 ec59007_1512_1_658 ec59007_1512_1_788 Bool.true Bool.false (ec59007_1512_1_830 ec59007_1512_1_628 Bool.true (nat_lit 99) (ec59007_1512_1_827 ec59007_1512_1_188 ec59007_1512_1_120 ec59007_1512_1_359 ec59007_1512_1_477 (ec59007_1512_1_1008 (nat_lit 20493) ec59007_1512_1_1959) (ec59007_1512_1_828 ec59007_1512_1_52 ec59007_1512_1_437 (nat_lit 1280) (ec59007_1512_1_809 ec59007_1512_1_152 ec59007_1512_1_52 ec59007_1512_1_610 ec59007_1512_1_814)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_1512_1_174 ec59007_1512_1_611 (Nat.add ec59007_1512_1_597 ec59007_1512_1_598) ec59007_1512_1_188 ec59007_1512_1_120 (Nat.mul (nat_lit 20493) ec59007_1512_1_256) (Nat.mul (nat_lit 1280) ec59007_1512_1_317) (ec59007_1512_1_712 ec59007_1512_1_133 ec59007_1512_1_256 (nat_lit 20493) (ec59007_1512_1_691 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1512_1_1564)) (ec59007_1512_1_711 ec59007_1512_1_52 ec59007_1512_1_317 (nat_lit 1280) (ec59007_1512_1_692 ec59007_1512_1_25 ec59007_1512_1_52 ec59007_1512_1_283 ec59007_1512_1_1331)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_695 ec59007_1512_1_597 ec59007_1512_1_598 Bool.true Bool.false (ec59007_1512_1_709 ec59007_1512_1_567 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_695 ec59007_1512_1_188 ec59007_1512_1_127 ec59007_1512_1_297 ec59007_1512_1_418 (ec59007_1512_1_711 ec59007_1512_1_133 ec59007_1512_1_258 (nat_lit 20493) (ec59007_1512_1_692 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_1512_1_1564)) (ec59007_1512_1_712 ec59007_1512_1_66 ec59007_1512_1_353 (nat_lit 12800) (ec59007_1512_1_691 ec59007_1512_1_108 ec59007_1512_1_66 ec59007_1512_1_482 ec59007_1512_1_693)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_1512_1_146 ec59007_1512_1_763 (Nat.add ec59007_1512_1_577 ec59007_1512_1_619) ec59007_1512_1_188 ec59007_1512_1_127 (Nat.mul (nat_lit 20493) ec59007_1512_1_225) (Nat.mul (nat_lit 12800) ec59007_1512_1_368) (ec59007_1512_1_857 ec59007_1512_1_133 ec59007_1512_1_225 (nat_lit 20493) (ec59007_1512_1_836 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1512_1_1846)) (ec59007_1512_1_858 ec59007_1512_1_66 ec59007_1512_1_368 (nat_lit 12800) (ec59007_1512_1_839 ec59007_1512_1_88 ec59007_1512_1_66 ec59007_1512_1_672 ec59007_1512_1_846)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_838 ec59007_1512_1_577 ec59007_1512_1_619 Bool.true Bool.false (ec59007_1512_1_861 ec59007_1512_1_541 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_838 ec59007_1512_1_207 ec59007_1512_1_519 ec59007_1512_1_295 ec59007_1512_1_356 (ec59007_1512_1_858 ec59007_1512_1_133 ec59007_1512_1_239 (nat_lit 69) (ec59007_1512_1_839 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_1512_1_1846)) (ec59007_1512_1_857 ec59007_1512_1_488 ec59007_1512_1_321 (nat_lit 100) (ec59007_1512_1_836 ec59007_1512_1_37 ec59007_1512_1_488 ec59007_1512_1_293 ec59007_1512_1_1537)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_1512_1_861 ec59007_1512_1_594 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_1512_1_838 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_1512_1_488) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_1512_1_66) ec59007_1512_1_381 ec59007_1512_1_404 (ec59007_1512_1_858 ec59007_1512_1_488 ec59007_1512_1_313 (nat_lit 594) (ec59007_1512_1_839 ec59007_1512_1_37 ec59007_1512_1_488 ec59007_1512_1_293 ec59007_1512_1_1537)) (ec59007_1512_1_857 ec59007_1512_1_66 ec59007_1512_1_362 (nat_lit 256) (ec59007_1512_1_836 ec59007_1512_1_88 ec59007_1512_1_66 ec59007_1512_1_672 ec59007_1512_1_846)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec59007_1512_1_709 ec59007_1512_1_563 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_695 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_1512_1_66) ec59007_1512_1_52 ec59007_1512_1_413 ec59007_1512_1_296 (ec59007_1512_1_711 ec59007_1512_1_66 ec59007_1512_1_349 (nat_lit 10) (ec59007_1512_1_692 ec59007_1512_1_108 ec59007_1512_1_66 ec59007_1512_1_482 ec59007_1512_1_693)) (ec59007_1512_1_691 ec59007_1512_1_25 ec59007_1512_1_52 ec59007_1512_1_283 ec59007_1512_1_1331) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec59007_1512_1_830 ec59007_1512_1_772 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_808 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_1512_1_125 ec59007_1512_1_52) ec59007_1512_1_54 ec59007_1512_1_651 ec59007_1512_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_1512_1_808 ec59007_1512_1_125 ec59007_1512_1_52 ec59007_1512_1_440 ec59007_1512_1_444 (ec59007_1512_1_821 ec59007_1512_1_61 ec59007_1512_1_407 (nat_lit 10) (ec59007_1512_1_812 ec59007_1512_1_97 ec59007_1512_1_61 ec59007_1512_1_478 ec59007_1512_1_1518)) (ec59007_1512_1_812 ec59007_1512_1_152 ec59007_1512_1_52 ec59007_1512_1_610 ec59007_1512_1_814)) (ec59007_1512_1_809 ec59007_1512_1_42 ec59007_1512_1_54 ec59007_1512_1_284 ec59007_1512_1_1813) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec59007_1512_1_2412 :
    @LT.lt Real Real.instLT ec59007_1512_1_203 ec59007_1512_1_124 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_1512_1_236 ec59007_1512_1_735 (Nat.add ec59007_1512_1_635 ec59007_1512_1_1148) ec59007_1512_1_203 ec59007_1512_1_124 (Nat.mul (nat_lit 5865) ec59007_1512_1_280) (Nat.mul (nat_lit 256) ec59007_1512_1_374) (ec59007_1512_1_828 ec59007_1512_1_133 ec59007_1512_1_280 (nat_lit 5865) (ec59007_1512_1_809 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_1512_1_1915)) (ec59007_1512_1_821 ec59007_1512_1_54 ec59007_1512_1_374 (nat_lit 256) (ec59007_1512_1_812 ec59007_1512_1_42 ec59007_1512_1_54 ec59007_1512_1_284 ec59007_1512_1_1813)) (nat_lit 499) ((by decide +kernel)) ec59007_1512_1_2398

private theorem ec59007_1512_1_2415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_807 (ec59007_1512_1_2194 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_807 (ec59007_1512_1_155 p) (ec59007_1512_1_2194 p c i) (ec59007_1512_1_2389 p c i)

private theorem ec59007_1512_1_2422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_1013 (Nat.add ec59007_1512_1_309 ec59007_1512_1_364) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_1013 ec59007_1512_1_203 ec59007_1512_1_124 ec59007_1512_1_309 ec59007_1512_1_364 (ec59007_1512_1_1039 ec59007_1512_1_133 ec59007_1512_1_248 (nat_lit 5865) (ec59007_1512_1_1016 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1512_1_1908)) (ec59007_1512_1_1029 ec59007_1512_1_54 ec59007_1512_1_333 (nat_lit 256) (ec59007_1512_1_1019 ec59007_1512_1_5 ec59007_1512_1_54 ec59007_1512_1_324 ec59007_1512_1_1725)) ec59007_1512_1_2412

private theorem ec59007_1512_1_2423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_1013 ec59007_1512_1_576 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_1013 (Nat.add ec59007_1512_1_549 ec59007_1512_1_576) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_1512_1_1013 ec59007_1512_1_549 ec59007_1512_1_576 Bool.true Bool.false ec59007_1512_1_2422

private theorem ec59007_1512_1_2431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_1512_1_1013 (Nat.add ec59007_1512_1_549 ec59007_1512_1_576) (Bool.or Bool.true Bool.false) :=
  ec59007_1512_1_2423 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_1512_1_1013 ec59007_1512_1_546 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_1512_1_1013 ec59007_1512_1_54 ec59007_1512_1_679 ec59007_1512_1_302 ec59007_1512_1_376 (ec59007_1512_1_1016 ec59007_1512_1_5 ec59007_1512_1_54 ec59007_1512_1_324 ec59007_1512_1_1725) (ec59007_1512_1_1019 ec59007_1512_1_70 ec59007_1512_1_679 ec59007_1512_1_481 ec59007_1512_1_1017) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_1512_1_665 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_1512_1_585)))

private theorem ec59007_1512_1_2447 :
    @LT.lt Real Real.instLT ec59007_1512_1_203 ec59007_1512_1_694 :=
  ec59007_1512_1_255 ec59007_1512_1_921 (Nat.add ec59007_1512_1_549 ec59007_1512_1_576) ec59007_1512_1_203 ec59007_1512_1_694 ec59007_1512_1_288 (Nat.mul (nat_lit 256) ec59007_1512_1_384) (ec59007_1512_1_1029 ec59007_1512_1_133 ec59007_1512_1_222 (nat_lit 5865) (ec59007_1512_1_1019 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_1512_1_1908)) (ec59007_1512_1_1039 ec59007_1512_1_679 ec59007_1512_1_384 (nat_lit 256) (ec59007_1512_1_1016 ec59007_1512_1_70 ec59007_1512_1_679 ec59007_1512_1_481 ec59007_1512_1_1017)) (nat_lit 0) ((by decide +kernel)) ec59007_1512_1_2431

private theorem ec59007_1512_1_2452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_795 (ec59007_1512_1_2184 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_795 (ec59007_1512_1_529 p) (ec59007_1512_1_2184 p c i) (ec59007_1512_1_2415 p c i)

private theorem ec59007_1512_1_2460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1044 p) (Nat.add ec59007_1512_1_309 ec59007_1512_1_417) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_1044 p) ec59007_1512_1_203 ec59007_1512_1_694 ec59007_1512_1_309 ec59007_1512_1_417 (ec59007_1512_1_1061 p ec59007_1512_1_133 ec59007_1512_1_248 (nat_lit 5865) (ec59007_1512_1_1057 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_1512_1_1924 p))) (ec59007_1512_1_1060 p ec59007_1512_1_679 ec59007_1512_1_376 (nat_lit 256) (ec59007_1512_1_1052 p ec59007_1512_1_70 ec59007_1512_1_679 (ec59007_1512_1_507 p) (ec59007_1512_1_1054 p))) ec59007_1512_1_2447

private theorem ec59007_1512_1_2462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1044 p) ec59007_1512_1_579 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1044 p) (Nat.add ec59007_1512_1_566 ec59007_1512_1_579) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_1044 p) ec59007_1512_1_566 ec59007_1512_1_579 Bool.true Bool.false (ec59007_1512_1_2460 p)

private theorem ec59007_1512_1_2491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_782 (ec59007_1512_1_2177 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_782 (ec59007_1512_1_83 p) (ec59007_1512_1_2177 p c i) (ec59007_1512_1_2452 p c i)

private theorem ec59007_1512_1_2495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1044 p) (Nat.add ec59007_1512_1_566 ec59007_1512_1_579) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_2462 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_1512_1_1044 p) ec59007_1512_1_552 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_1044 p) ec59007_1512_1_679 (ec59007_1512_1_155 p) ec59007_1512_1_384 ec59007_1512_1_333 (ec59007_1512_1_1057 p ec59007_1512_1_70 ec59007_1512_1_679 (ec59007_1512_1_507 p) (ec59007_1512_1_1054 p)) (ec59007_1512_1_1052 p ec59007_1512_1_5 (ec59007_1512_1_155 p) ec59007_1512_1_324 (ec59007_1512_1_1766 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_1512_1_665 (ec59007_1512_1_103 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_1512_1_2228)))

private theorem ec59007_1512_1_2504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1512_1_203 (ec59007_1512_1_240 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_255 (ec59007_1512_1_954 p) (Nat.add ec59007_1512_1_566 ec59007_1512_1_579) ec59007_1512_1_203 (ec59007_1512_1_240 p) ec59007_1512_1_288 (Nat.mul (nat_lit 256) ec59007_1512_1_302) (ec59007_1512_1_1060 p ec59007_1512_1_133 ec59007_1512_1_222 (nat_lit 5865) (ec59007_1512_1_1052 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_1512_1_1924 p))) (ec59007_1512_1_1061 p (ec59007_1512_1_155 p) ec59007_1512_1_302 (nat_lit 256) (ec59007_1512_1_1057 p ec59007_1512_1_5 (ec59007_1512_1_155 p) ec59007_1512_1_324 (ec59007_1512_1_1766 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_1512_1_2495 p)

private theorem ec59007_1512_1_2512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) (Nat.add ec59007_1512_1_314 ec59007_1512_1_399) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_1512_1_907 p) ec59007_1512_1_203 (ec59007_1512_1_240 p) ec59007_1512_1_314 ec59007_1512_1_399 (ec59007_1512_1_913 p ec59007_1512_1_133 ec59007_1512_1_238 (nat_lit 5865) (ec59007_1512_1_906 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_1512_1_1880 p))) (ec59007_1512_1_914 p (ec59007_1512_1_155 p) ec59007_1512_1_383 (nat_lit 256) (ec59007_1512_1_896 p ec59007_1512_1_80 (ec59007_1512_1_155 p) (ec59007_1512_1_697 p) (ec59007_1512_1_900 p))) (ec59007_1512_1_2504 p)

private theorem ec59007_1512_1_2514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_1512_1_565) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_912 p ec59007_1512_1_565 Bool.true (nat_lit 299) (ec59007_1512_1_2512 p)

private theorem ec59007_1512_1_2515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) ec59007_1512_1_600 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) (Nat.add ec59007_1512_1_599 ec59007_1512_1_600) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_1512_1_907 p) ec59007_1512_1_599 ec59007_1512_1_600 Bool.true Bool.false (ec59007_1512_1_2514 p)

private theorem ec59007_1512_1_2524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_497 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_768) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_768 (ec59007_1512_1_2170 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_768 (ec59007_1512_1_497 p) (ec59007_1512_1_2170 p c i) (ec59007_1512_1_2491 p c i)

private theorem ec59007_1512_1_2527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_907 p) (Nat.add ec59007_1512_1_599 ec59007_1512_1_600) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_2515 p (ec59007_1512_1_912 p ec59007_1512_1_568 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_1512_1_907 p) (ec59007_1512_1_220 p) (ec59007_1512_1_529 p) ec59007_1512_1_411 ec59007_1512_1_290 (ec59007_1512_1_913 p (ec59007_1512_1_155 p) ec59007_1512_1_363 (nat_lit 300) (ec59007_1512_1_906 p ec59007_1512_1_80 (ec59007_1512_1_155 p) (ec59007_1512_1_697 p) (ec59007_1512_1_900 p))) (ec59007_1512_1_896 p ec59007_1512_1_19 (ec59007_1512_1_529 p) ec59007_1512_1_331 (ec59007_1512_1_1590 p)) (ec59007_1512_1_429 p)))

private theorem ec59007_1512_1_2541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1512_1_193 (ec59007_1512_1_560 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_1512_1_164 (ec59007_1512_1_803 p) (Nat.add ec59007_1512_1_599 ec59007_1512_1_600) ec59007_1512_1_193 (ec59007_1512_1_560 p) (Nat.mul (nat_lit 439875) ec59007_1512_1_229) (Nat.mul (nat_lit 64) ec59007_1512_1_328) (ec59007_1512_1_914 p ec59007_1512_1_133 ec59007_1512_1_229 (nat_lit 439875) (ec59007_1512_1_896 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_1512_1_1880 p))) (ec59007_1512_1_913 p (ec59007_1512_1_529 p) ec59007_1512_1_328 (nat_lit 64) (ec59007_1512_1_906 p ec59007_1512_1_19 (ec59007_1512_1_529 p) ec59007_1512_1_331 (ec59007_1512_1_1590 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_1512_1_2527 p)

private theorem ec59007_1512_1_2555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add ec59007_1512_1_354 ec59007_1512_1_460) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1208 p ec59007_1512_1_193 (ec59007_1512_1_560 p) ec59007_1512_1_354 ec59007_1512_1_460 (ec59007_1512_1_1217 p ec59007_1512_1_133 ec59007_1512_1_304 (nat_lit 439875) (ec59007_1512_1_1200 p (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_1512_1_2048 p))) (ec59007_1512_1_1211 p (ec59007_1512_1_529 p) ec59007_1512_1_441 (nat_lit 64) (ec59007_1512_1_1201 p ec59007_1512_1_182 (ec59007_1512_1_529 p) ec59007_1512_1_786 (ec59007_1512_1_1199 p))) (ec59007_1512_1_2541 p)

private theorem ec59007_1512_1_2556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_1512_1_631) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1209 p ec59007_1512_1_631 Bool.true (nat_lit 9) (ec59007_1512_1_2555 p)

private theorem ec59007_1512_1_2558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) ec59007_1512_1_425 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add ec59007_1512_1_655 ec59007_1512_1_425) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1206 p ec59007_1512_1_655 ec59007_1512_1_425 Bool.true Bool.true (ec59007_1512_1_2556 p)

private theorem ec59007_1512_1_2564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_759 (ec59007_1512_1_2160 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_759 (ec59007_1512_1_490 p) (ec59007_1512_1_2160 p c i) (ec59007_1512_1_2526 p c i)

private theorem ec59007_1512_1_2570 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add ec59007_1512_1_655 ec59007_1512_1_425) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_2558 p (ec59007_1512_1_1209 p ec59007_1512_1_360 Bool.true (nat_lit 4370077) (ec59007_1512_1_1208 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_133 (nat_lit 0) ec59007_1512_1_292 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_1512_1_1202 p)) (ec59007_1512_1_2073 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_1512_1_2593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_747 (ec59007_1512_1_2148 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_747 (ec59007_1512_1_161 p) (ec59007_1512_1_2148 p c i) (ec59007_1512_1_2564 p c i)

private theorem ec59007_1512_1_2611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_1202 p) (Nat.add ec59007_1512_1_792 ec59007_1512_1_798) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_1512_1_1206 p ec59007_1512_1_792 ec59007_1512_1_798 Bool.true Bool.true (ec59007_1512_1_1206 p ec59007_1512_1_450 ec59007_1512_1_634 Bool.false Bool.true (ec59007_1512_1_1209 p ec59007_1512_1_415 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_1512_1_1202 p) ec59007_1512_1_191 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_1512_1_375 (nat_lit 0) (ec59007_1512_1_1200 p ec59007_1512_1_47 ec59007_1512_1_191 ec59007_1512_1_315 (ec59007_1512_1_1985 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_1512_1_1202 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_1512_1_191 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_1512_1_1209 p ec59007_1512_1_614 Bool.true (nat_lit 4095) (ec59007_1512_1_1208 p ec59007_1512_1_517 ec59007_1512_1_189 ec59007_1512_1_432 ec59007_1512_1_366 (ec59007_1512_1_1217 p ec59007_1512_1_488 ec59007_1512_1_403 (nat_lit 10) (ec59007_1512_1_1200 p ec59007_1512_1_71 ec59007_1512_1_488 ec59007_1512_1_528 (ec59007_1512_1_1875 p))) (ec59007_1512_1_1211 p ec59007_1512_1_133 ec59007_1512_1_292 (nat_lit 7) (ec59007_1512_1_2073 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_1512_1_111 ec59007_1512_1_667 (Nat.add ec59007_1512_1_279 ec59007_1512_1_232) ec59007_1512_1_517 ec59007_1512_1_189 (Nat.mul (nat_lit 10) ec59007_1512_1_228) (Nat.mul (nat_lit 7) ec59007_1512_1_177) (ec59007_1512_1_751 ec59007_1512_1_488 ec59007_1512_1_228 (nat_lit 10) (ec59007_1512_1_739 ec59007_1512_1_48 ec59007_1512_1_488 ec59007_1512_1_301 ec59007_1512_1_736)) (ec59007_1512_1_746 ec59007_1512_1_133 ec59007_1512_1_177 (nat_lit 7) (ec59007_1512_1_742 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1512_1_1409)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_1512_1_740 ec59007_1512_1_519 ec59007_1512_1_186 ec59007_1512_1_279 ec59007_1512_1_232 (ec59007_1512_1_746 ec59007_1512_1_488 ec59007_1512_1_266 (nat_lit 100) (ec59007_1512_1_742 ec59007_1512_1_48 ec59007_1512_1_488 ec59007_1512_1_301 ec59007_1512_1_736)) (ec59007_1512_1_751 ec59007_1512_1_133 ec59007_1512_1_150 (nat_lit 70) (ec59007_1512_1_739 (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_1512_1_1409)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_1512_1_2570 p)

private theorem ec59007_1512_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_730 (ec59007_1512_1_2139 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_730 (ec59007_1512_1_627 p) (ec59007_1512_1_2139 p c i) (ec59007_1512_1_2593 p c i)

private theorem ec59007_1512_1_2632 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1512_1_618 (ec59007_1512_1_529 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_1512_1_250 (ec59007_1512_1_1122 p) (Nat.add ec59007_1512_1_792 ec59007_1512_1_798) ec59007_1512_1_618 (ec59007_1512_1_529 p) (Nat.add ec59007_1512_1_367 ec59007_1512_1_436) (ec59007_1512_1_275 ec59007_1512_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_1512_1_1202 p) ec59007_1512_1_191 ec59007_1512_1_505 ec59007_1512_1_367 ec59007_1512_1_436 (ec59007_1512_1_1201 p ec59007_1512_1_47 ec59007_1512_1_191 ec59007_1512_1_315 (ec59007_1512_1_1985 p)) (ec59007_1512_1_1211 p ec59007_1512_1_488 ec59007_1512_1_401 (nat_lit 64) (ec59007_1512_1_1201 p ec59007_1512_1_71 ec59007_1512_1_488 ec59007_1512_1_528 (ec59007_1512_1_1875 p)))) (ec59007_1512_1_1200 p ec59007_1512_1_182 (ec59007_1512_1_529 p) ec59007_1512_1_786 (ec59007_1512_1_1199 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_1512_1_2611 p)

private theorem ec59007_1512_1_2650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_710 (ec59007_1512_1_2129 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_710 (ec59007_1512_1_484 p) (ec59007_1512_1_2129 p c i) (ec59007_1512_1_2619 p c i)

private theorem ec59007_1512_1_2652 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_502 p) ec59007_1512_1_209 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_1512_1_502 p) ec59007_1512_1_209) (ec59007_1512_1_529 p) ec59007_1512_1_618 (ec59007_1512_1_74 (nat_lit 64) (ec59007_1512_1_502 p) ec59007_1512_1_133 ((ec59007_1512_1_421 p).1 (ec59007_1512_1_2248 p))) (ec59007_1512_1_2632 p)

private theorem ec59007_1512_1_2653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_1512_1_209 (ec59007_1512_1_502 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_1512_1_502 p) ec59007_1512_1_209 (ec59007_1512_1_2652 p)

private theorem ec59007_1512_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_685 (ec59007_1512_1_2119 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_685 (ec59007_1512_1_176 p) (ec59007_1512_1_2119 p c i) (ec59007_1512_1_2650 p c i)

private theorem ec59007_1512_1_2697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_668 (ec59007_1512_1_2096 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_668 (ec59007_1512_1_946 p) (ec59007_1512_1_2096 p c i) (ec59007_1512_1_2671 p c i)

private theorem ec59007_1512_1_2730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_643 (ec59007_1512_1_2076 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_643 (ec59007_1512_1_1076 p) (ec59007_1512_1_2076 p c i) (ec59007_1512_1_2697 p c i)

private theorem ec59007_1512_1_2758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_625 (ec59007_1512_1_2068 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_625 (ec59007_1512_1_51 p) (ec59007_1512_1_2068 p c i) (ec59007_1512_1_2730 p c i)

private theorem ec59007_1512_1_2773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_603 (ec59007_1512_1_2057 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_603 (ec59007_1512_1_493 p) (ec59007_1512_1_2057 p c i) (ec59007_1512_1_2758 p c i)

private theorem ec59007_1512_1_2800 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_589 (ec59007_1512_1_2045 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_589 (ec59007_1512_1_59 p) (ec59007_1512_1_2045 p c i) (ec59007_1512_1_2773 p c i)

private theorem ec59007_1512_1_2829 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_572 (ec59007_1512_1_2014 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_572 (ec59007_1512_1_495 p) (ec59007_1512_1_2014 p c i) (ec59007_1512_1_2800 p c i)

private theorem ec59007_1512_1_2854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_554 (ec59007_1512_1_1994 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_554 (ec59007_1512_1_501 p) (ec59007_1512_1_1994 p c i) (ec59007_1512_1_2829 p c i)

private theorem ec59007_1512_1_2877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_520 (ec59007_1512_1_1964 p c i) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_520 (ec59007_1512_1_543 p) (ec59007_1512_1_1964 p c i) (ec59007_1512_1_2854 p c i)

private theorem ec59007_1512_1_2916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_483 (ec59007_1512_1_1943 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_483 (ec59007_1512_1_99 p i) (ec59007_1512_1_1943 p c) (ec59007_1512_1_2877 p c i)

private theorem ec59007_1512_1_2946 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_471 (ec59007_1512_1_1916 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (ec59007_1512_1_502 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_1512_1_879 ec59007_1512_1_471) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2255 p c i ec59007_1512_1_471 (ec59007_1512_1_502 p) (ec59007_1512_1_1916 p c) (ec59007_1512_1_2916 p c i)

private theorem ec59007_1512_1_2977 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_448 (ec59007_1512_1_1860 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_448 (ec59007_1512_1_547 p) (ec59007_1512_1_1860 p c) (ec59007_1512_1_2946 p c i)

private theorem ec59007_1512_1_3002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_1512_1_196 c)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 ec59007_1512_1_414) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_414 (ec59007_1512_1_1830 p c) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_414 (ec59007_1512_1_196 c) (ec59007_1512_1_1830 p c) (ec59007_1512_1_2977 p c i)

private theorem ec59007_1512_1_3029 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_497 p) ec59007_1512_1_1333 → @LE.le Real Real.instLE (ec59007_1512_1_196 c) (ec59007_1512_1_497 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1042 ec59007_1512_1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2268 p c i (ec59007_1512_1_196 c) (ec59007_1512_1_497 p) ec59007_1512_1_1042 ec59007_1512_1_1333 (ec59007_1512_1_3002 p c i)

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

private theorem ec59007_1512_1_3165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i) ec59007_1512_1_10 ec59007_1512_1_311 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2257 p c i ec59007_1512_1_10 (ec59007_1512_1_532 p) ec59007_1512_1_311 (ec59007_1512_1_3139 p c i)

private theorem ec59007_1512_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1169407678713443044964184332221820436480) ec59007_1512_1_879 (ec59007_1512_1_2246 p c i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_1512_1_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_1512_1_879 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2259 p c i (nat_lit 1) ec59007_1512_1_133 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1169407678713443044964184332221820436480)) (ec59007_1512_1_3165 p c i)

private theorem ec59007_1512_1_3201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_1512_1_133)) (Nat.mul (nat_lit 18446744073709551616) ec59007_1512_1_901) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2262 p c i ec59007_1512_1_133 ec59007_1512_1_901 (nat_lit 18446744073709551616) (ec59007_1512_1_3188 p c i)

private theorem ec59007_1512_1_3223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_1512_1_2258 p c i) (ec59007_1512_1_502 p) ec59007_1512_1_1086 → @LT.lt Real Real.instLT ec59007_1512_1_209 (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_918 ec59007_1512_1_1086) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2266 p c i ec59007_1512_1_209 (ec59007_1512_1_502 p) ec59007_1512_1_918 ec59007_1512_1_1086 (ec59007_1512_1_3201 p c i)

private theorem ec59007_1512_1_3295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LE.le Real Real.instLE (ec59007_1512_1_196 c) (ec59007_1512_1_497 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1042 ec59007_1512_1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3029 p c i (ec59007_1512_1_2524 p c i)

private theorem ec59007_1512_1_3312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1042 ec59007_1512_1_1333) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (hc : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3295 p c i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec59007_1512_1_137 c) (ec59007_1512_1_473 p) hc (Real.log_natCast_nonneg c) (ec59007_1512_1_2187 p))

private theorem ec59007_1512_1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 6553599)) ec59007_1512_1_1629) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (hc : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1629 Bool.false (nat_lit 6553599) (ec59007_1512_1_3312 p c hc i)

private theorem ec59007_1512_1_3715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), @LT.lt Real Real.instLT ec59007_1512_1_209 (ec59007_1512_1_502 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_918 ec59007_1512_1_1086) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3223 p c i (ec59007_1512_1_2947 p c i)

private theorem ec59007_1512_1_3793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_918 ec59007_1512_1_1086) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3715 p c i (ec59007_1512_1_2653 p)

private theorem ec59007_1512_1_3794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.mul (Nat.succ (nat_lit 15848429322279321598)) ec59007_1512_1_1496) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2261 p c i ec59007_1512_1_1496 Bool.true (nat_lit 15848429322279321598) (ec59007_1512_1_3793 p c i)

private theorem ec59007_1512_1_3799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_1644 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1515 ec59007_1512_1_1644) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1515 ec59007_1512_1_1644 Bool.true Bool.false (ec59007_1512_1_3794 p c i)

private theorem ec59007_1512_1_3935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1515 ec59007_1512_1_1644) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (hc : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_3799 p c i (ec59007_1512_1_3334 p c hc i)

private theorem ec59007_1512_1_3938_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat), @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) → ∀ (i : OAI.NumberTheory.ABC.Effective.Params.Label p), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) ec59007_1512_1_2031 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_1512_1_2258 p c i) (Nat.add ec59007_1512_1_1939 ec59007_1512_1_2031) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (c : Nat) (hc : @LE.le Real Real.instLE (Real.log (@Nat.cast Real Real.instNatCast c)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))))) (i : OAI.NumberTheory.ABC.Effective.Params.Label p) ↦ ec59007_1512_1_2264 p c i ec59007_1512_1_1939 ec59007_1512_1_2031 Bool.true Bool.false (ec59007_1512_1_3935 p c hc i)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_1512_1_3938_q842_oai
