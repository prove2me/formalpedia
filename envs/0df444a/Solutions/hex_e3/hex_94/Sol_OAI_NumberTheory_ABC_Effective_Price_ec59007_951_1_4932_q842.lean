-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:37:06.765869+00:00
-- url     : https://prove2.me/submissions/2f31735c-4129-4835-9cf9-5a5ff55db8f7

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
import Definitions.hex_6c.hex_03.Def_OAIQ842AE014
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_1f.hex_d7.Thm_OAI_NumberTheory_ABC_Scale_N_pos_q842
import Theorems.hex_ef.hex_40.Thm_OAI_NumberTheory_ABC_Scale_log_N_le_q842
import Theorems.hex_93.hex_6d.Thm_OAI_NumberTheory_ABC_Scale_mstar_pos_q842
import Theorems.hex_32.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natEq_q842
import Theorems.hex_ce.hex_bc.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natLt_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_fd.hex_50.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLE_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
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
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_b1.hex_5b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLe_q842
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_85.hex_e0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_lift_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_72.hex_ab.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_zeroLinear_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_20.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_pow_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_97.hex_6c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_le_q842
import Theorems.hex_e0.hex_92.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_weak_mul_rules_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_77.hex_17.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWS_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842

section
-- module Solutions.OAIQ842AE.ABC_ScaleBounds
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Basic bounds for scale parameters
-/

section
namespace OAI.NumberTheory.ABC.Scale

variable (σ : Scale)

instance instNeZeroNatMstar : NeZero σ.mstar := ⟨σ.mstar_pos_q842.ne'⟩
instance instNeZeroNatN_1 : NeZero σ.N := ⟨σ.N_pos_q842.ne'⟩

end OAI.NumberTheory.ABC.Scale
end
end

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

private theorem ec59007_951_1_6 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec59007_951_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

private theorem ec59007_951_1_88 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_32 p)

private theorem ec59007_951_1_124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_1 p)

private theorem ec59007_951_1_143 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false (nat_lit 0)

private theorem ec59007_951_1_165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_6 p).2.2.2.2.2

private theorem ec59007_951_1_184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_165 p).1

private theorem ec59007_951_1_191 :
    ∀ (b : Nat), @LT.lt Nat instLTNat ec59007_951_1_142 b → And (@LT.lt Real Real.instLT (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@Nat.cast Real Real.instNatCast b)) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (@Nat.cast Real Real.instNatCast ec59007_951_1_142) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast b)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLt_q842 ec59007_951_1_142

private theorem ec59007_951_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_114 p)

private theorem ec59007_951_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_167 p)

private theorem ec59007_951_1_286 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

private theorem ec59007_951_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) ec59007_951_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_pow_q842 (OAI.NumberTheory.ABC.Effective.Params.k p) ec59007_951_1_139

private theorem ec59007_951_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) y → @LE.le Real Real.instLE y (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) y)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_194 p)

private theorem ec59007_951_1_354 :
    ∀ (y : Real), @LE.le Real Real.instLE ec59007_951_1_168 y → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) ec59007_951_1_168 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_168

private theorem ec59007_951_1_359 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s ec59007_951_1_246 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_364 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_375 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_411 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_418 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_435 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec59007_951_1_256 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_441 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_458 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_463 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec59007_951_1_246) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec59007_951_1_246 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec59007_951_1_246

private theorem ec59007_951_1_466 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec59007_951_1_256), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 s ec59007_951_1_256 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec59007_951_1_256

private theorem ec59007_951_1_470 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 → @LT.lt Real Real.instLT ec59007_951_1_324 c → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWS_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324

private theorem ec59007_951_1_482 :
    ∀ (c : Real), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 → @LE.le Real Real.instLE ec59007_951_1_310 c → @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310

private theorem ec59007_951_1_633 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_310 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

private theorem ec59007_951_1_639 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 718) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 7) (nat_lit 256) (nat_lit 718) (nat_lit 719) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_642 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1832) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 143) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 143) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 143) (nat_lit 256) (nat_lit 1832) (nat_lit 1833) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_643 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1001) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 143) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 1001) (nat_lit 1) (nat_lit 7) (nat_lit 143) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_647 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

private theorem ec59007_951_1_649 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec59007_951_1_650 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_102 p) → @LE.le Real Real.instLE (ec59007_951_1_102 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_102 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_102 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_102 p)

private theorem ec59007_951_1_745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_119 ((by decide +kernel))).2

private theorem ec59007_951_1_747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec59007_951_1_104 p) ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

private theorem ec59007_951_1_748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1 p) → @LE.le Real Real.instLE (ec59007_951_1_1 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_124 p ec59007_951_1_152 ((by decide +kernel))).2

private theorem ec59007_951_1_757 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_119)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_119 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_745 p).2.1

private theorem ec59007_951_1_758 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_152 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_748 p).2.1

private theorem ec59007_951_1_811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_104 p) → @LE.le Real Real.instLE (ec59007_951_1_104 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec59007_951_1_104 p) ec59007_951_1_103 ((by decide +kernel))).2

private theorem ec59007_951_1_812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_114 p) → @LE.le Real Real.instLE (ec59007_951_1_114 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_278 p ec59007_951_1_139 ((by decide +kernel))).2

private theorem ec59007_951_1_816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p)

private theorem ec59007_951_1_817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_114 p) ec59007_951_1_139)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_812 p).2.1

private theorem ec59007_951_1_818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec59007_951_1_103 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).2.1

private theorem ec59007_951_1_940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec59007_951_1_922 p)

private theorem ec59007_951_1_959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec59007_951_1_922 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).1

private theorem ec59007_951_1_962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec59007_951_1_922 p))) (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_940 p).2

private theorem ec59007_951_1_988 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1003 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_150 ec59007_951_1_853 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1006 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_150 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853

private theorem ec59007_951_1_1062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_243 p) (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_102 p) (ec59007_951_1_243 p) (ec59007_951_1_816 p)

private theorem ec59007_951_1_1072 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec59007_951_1_875 ec59007_951_1_113) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec59007_951_1_113) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec59007_951_1_113) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec59007_951_1_875 ec59007_951_1_113 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec59007_951_1_1076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (@Nat.cast Real Real.instNatCast (ec59007_951_1_12 p)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_864 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natEq_q842 (ec59007_951_1_12 p) (ec59007_951_1_864 p) (ec59007_951_1_165 p).2.1

private theorem ec59007_951_1_1093 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec59007_951_1_887 (ec59007_951_1_194 p)) (ec59007_951_1_194 p) Bool.false (nat_lit 1001) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec59007_951_1_887 (ec59007_951_1_194 p) Bool.false (nat_lit 1001) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 1001))

private theorem ec59007_951_1_1119 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_324 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_324 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.zeroLinear_q842 ec59007_951_1_324 ec59007_951_1_168 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 ec59007_951_1_142))

private theorem ec59007_951_1_1180 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  ec59007_951_1_364 ec59007_951_1_1069

private theorem ec59007_951_1_1183 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1189 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1190 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_235 ec59007_951_1_1065 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1191 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 ec59007_951_1_256 ec59007_951_1_1069 :=
  ec59007_951_1_466 ec59007_951_1_1069

private theorem ec59007_951_1_1194 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_235 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065

private theorem ec59007_951_1_1195 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  ec59007_951_1_458 ec59007_951_1_1069

private theorem ec59007_951_1_1196 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 d t :=
  ec59007_951_1_418 ec59007_951_1_1069

private theorem ec59007_951_1_1202 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1179 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1179 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1179

private theorem ec59007_951_1_1210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1193 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1193

private theorem ec59007_951_1_1215 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1193 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1193 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1193 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1193

private theorem ec59007_951_1_1217 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1218 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_260 ec59007_951_1_1090 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1221 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090

private theorem ec59007_951_1_1227 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1224 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1228 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1235 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1224 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1224

private theorem ec59007_951_1_1244 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141

private theorem ec59007_951_1_1245 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1246 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 ec59007_951_1_106 ec59007_951_1_1136 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136

private theorem ec59007_951_1_1247 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_148 ec59007_951_1_1151 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1248 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3896) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3896) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136

private theorem ec59007_951_1_1250 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 ec59007_951_1_132 ec59007_951_1_1141 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141

private theorem ec59007_951_1_1251 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3896) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3896) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3896) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_106 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136

private theorem ec59007_951_1_1254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_897 p) (ec59007_951_1_895 p)

private theorem ec59007_951_1_1257 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8352) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8352) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8352) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_132 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141

private theorem ec59007_951_1_1258 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_148 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151

private theorem ec59007_951_1_1271 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_159 ec59007_951_1_1174 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) ec59007_951_1_133 (ec59007_951_1_1178 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)

private theorem ec59007_951_1_1277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)

private theorem ec59007_951_1_1278 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_897 p) → @LE.le Real Real.instLE (ec59007_951_1_897 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).2.2.2.2

private theorem ec59007_951_1_1284 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_117 ec59007_951_1_1173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1285 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 804) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 804) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 804) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_133 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p)

private theorem ec59007_951_1_1288 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_159 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174

private theorem ec59007_951_1_1290 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_117 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173

private theorem ec59007_951_1_1298 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1274

private theorem ec59007_951_1_1304 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1274 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1274

private theorem ec59007_951_1_1339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_144 (ec59007_951_1_1239 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_144 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)

private theorem ec59007_951_1_1359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1342 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1342 p)

private theorem ec59007_951_1_1364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1342 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1342 p)

private theorem ec59007_951_1_1426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1112 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1112 p) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_1112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_1112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1112 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1112 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_1112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_1112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1112 p) → @LE.le Real Real.instLE (ec59007_951_1_1112 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_895 p) → @LE.le Real Real.instLE (ec59007_951_1_895 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec59007_951_1_1112 p) (ec59007_951_1_895 p)

private theorem ec59007_951_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_929 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p)

private theorem ec59007_951_1_1432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) ec59007_951_1_146 (ec59007_951_1_1337 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)

private theorem ec59007_951_1_1439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_146 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)

private theorem ec59007_951_1_1443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_146 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p)

private theorem ec59007_951_1_1445 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1446 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_291 p (ec59007_951_1_1333 p)

private theorem ec59007_951_1_1453 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_369 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1456 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_369 ec59007_951_1_1283 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283

private theorem ec59007_951_1_1460 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1461 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1463 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1464 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1465 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1442

private theorem ec59007_951_1_1467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_941 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_114 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_65 p) (ec59007_951_1_959 p)

private theorem ec59007_951_1_1470 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1471 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_279 ec59007_951_1_1346 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1473 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_239 ec59007_951_1_1338 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1478 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_279 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1483 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1484 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_194 p) → @LE.le Real Real.instLE (ec59007_951_1_194 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1333 p) → @LE.le Real Real.instLE (ec59007_951_1_1333 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).2.2.2.2

private theorem ec59007_951_1_1490 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_239 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338

private theorem ec59007_951_1_1493 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346

private theorem ec59007_951_1_1498 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_444 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.mul (Nat.succ n) ec59007_951_1_444) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1342 p) ec59007_951_1_444

private theorem ec59007_951_1_1502 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1504 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1488 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1505 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1488 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1488

private theorem ec59007_951_1_1508 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1469 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1469

private theorem ec59007_951_1_1510 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_163 ec59007_951_1_1399 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1535 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1536 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_163 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399

private theorem ec59007_951_1_1544 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_930 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p)

private theorem ec59007_951_1_1576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_167 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_470 (ec59007_951_1_167 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_32 p) (OAI.NumberTheory.ABC.Scale.mstar_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1

private theorem ec59007_951_1_1584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_226 (ec59007_951_1_1422 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_226 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p)

private theorem ec59007_951_1_1613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1604 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1604 p)

private theorem ec59007_951_1_1647 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Nat.cast Real Real.instNatCast (ec59007_951_1_32 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_88 p).2 (ec59007_951_1_1576 p)

private theorem ec59007_951_1_1648 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_398 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003

private theorem ec59007_951_1_1667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_285 p (ec59007_951_1_1551 p)

private theorem ec59007_951_1_1686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_167 p) → @LE.le Real Real.instLE (ec59007_951_1_167 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec59007_951_1_1551 p) → @LE.le Real Real.instLE (ec59007_951_1_1551 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).2.2.2.2

private theorem ec59007_951_1_1687 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec59007_951_1_1158 Bool.false (nat_lit 10000000000) (nat_lit 1) ec59007_951_1_1072

private theorem ec59007_951_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_922 p) (ec59007_951_1_984 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_984 p) (ec59007_951_1_922 p) (ec59007_951_1_962 p)

private theorem ec59007_951_1_1708 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_1587 p)

private theorem ec59007_951_1_1709 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_1587 p)

private theorem ec59007_951_1_1714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_1587 p)

private theorem ec59007_951_1_1715 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) ec59007_951_1_256 (ec59007_951_1_1587 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_1587 p)

private theorem ec59007_951_1_1717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1707 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1707 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1707 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1707 p)

private theorem ec59007_951_1_1721 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_518 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1442 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_518) :=
  ec59007_951_1_1465 ec59007_951_1_168 ec59007_951_1_518

private theorem ec59007_951_1_1727 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1707 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1707 p)

private theorem ec59007_951_1_1739 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 d t :=
  ec59007_951_1_375 ec59007_951_1_1624

private theorem ec59007_951_1_1740 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (b : Real), (@LE.le Real Real.instLE (ec59007_951_1_1726 p) b → False) → @LT.lt Real Real.instLT b (ec59007_951_1_1726 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_1726 p)

private theorem ec59007_951_1_1741 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_246 ec59007_951_1_1624 :=
  ec59007_951_1_359 ec59007_951_1_1624

private theorem ec59007_951_1_1742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  ec59007_951_1_411 ec59007_951_1_1624

private theorem ec59007_951_1_1743 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  ec59007_951_1_441 ec59007_951_1_1624

private theorem ec59007_951_1_1757 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1760 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec59007_951_1_1745 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1745

private theorem ec59007_951_1_1771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_441 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_246 (ec59007_951_1_1669 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_359 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_375 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_246 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_411 (ec59007_951_1_1669 p)

private theorem ec59007_951_1_1789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1780 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1780 p)

private theorem ec59007_951_1_1809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_951_1_1726 p)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec59007_951_1_1726 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec59007_951_1_1726 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) y) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_143 (nat_lit 0) (ec59007_951_1_1726 p)

private theorem ec59007_951_1_1817 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_640 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) ec59007_951_1_888 t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.add ec59007_951_1_640 ec59007_951_1_888) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1342 p) ec59007_951_1_640 ec59007_951_1_888

private theorem ec59007_951_1_1925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_969 p) (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_351 p) (ec59007_951_1_969 p) (ec59007_951_1_1544 p)

private theorem ec59007_951_1_1956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_421 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_421 (ec59007_951_1_1860 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1959 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_421 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)

private theorem ec59007_951_1_1961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1966 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_1957 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_1976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1957 p)

private theorem ec59007_951_1_2008 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 ec59007_951_1_156 ec59007_951_1_856 :=
  ec59007_951_1_1196 ec59007_951_1_156 ec59007_951_1_95 ec59007_951_1_856 ec59007_951_1_1191

private theorem ec59007_951_1_2009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_975 p) (ec59007_951_1_969 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_969 p) (ec59007_951_1_975 p) (ec59007_951_1_1430 p)

private theorem ec59007_951_1_2014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_107 ec59007_951_1_858 :=
  ec59007_951_1_1189 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190

private theorem ec59007_951_1_2051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_161 ec59007_951_1_898 :=
  ec59007_951_1_1221 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220

private theorem ec59007_951_1_2061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_288 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_482 (ec59007_951_1_288 p) ec59007_951_1_633 (ec59007_951_1_354 (ec59007_951_1_178 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec59007_951_1_50 p)).2 (ec59007_951_1_470 (ec59007_951_1_178 p) ec59007_951_1_1119 (ec59007_951_1_191 (ec59007_951_1_50 p) (OAI.NumberTheory.ABC.Scale.N_pos_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p))).1)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)

private theorem ec59007_951_1_2088 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 ec59007_951_1_44 ec59007_951_1_1011 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 ec59007_951_1_44 ec59007_951_1_95 ec59007_951_1_1011 ec59007_951_1_1250

private theorem ec59007_951_1_2089 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_1014 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247

private theorem ec59007_951_1_2090 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 ec59007_951_1_42 ec59007_951_1_1012 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 ec59007_951_1_42 ec59007_951_1_87 ec59007_951_1_1012 ec59007_951_1_1246

private theorem ec59007_951_1_2106 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_521 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284

private theorem ec59007_951_1_2107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) ec59007_951_1_28 (ec59007_951_1_1035 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) ec59007_951_1_28 (ec59007_951_1_102 p) (ec59007_951_1_1035 p) (ec59007_951_1_1276 p)

private theorem ec59007_951_1_2113 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_85 ec59007_951_1_545 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271

private theorem ec59007_951_1_2184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_30 (ec59007_951_1_636 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)

private theorem ec59007_951_1_2186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_144 ec59007_951_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1347 p ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)

private theorem ec59007_951_1_2231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_418 (ec59007_951_1_2172 p)

private theorem ec59007_951_1_2232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) ec59007_951_1_256 (ec59007_951_1_2172 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_466 (ec59007_951_1_2172 p)

private theorem ec59007_951_1_2233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_458 (ec59007_951_1_2172 p)

private theorem ec59007_951_1_2235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_256 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_364 (ec59007_951_1_2172 p)

private theorem ec59007_951_1_2237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2234 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2234 p)

private theorem ec59007_951_1_2239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2234 p)

private theorem ec59007_951_1_2268 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_245 ec59007_951_1_1103 :=
  ec59007_951_1_1445 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456

private theorem ec59007_951_1_2282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) ec59007_951_1_55 (ec59007_951_1_594 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) ec59007_951_1_55 (ec59007_951_1_1112 p) (ec59007_951_1_594 p) (ec59007_951_1_1432 p)

private theorem ec59007_951_1_2285 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 ec59007_951_1_75 ec59007_951_1_397 :=
  ec59007_951_1_1189 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014

private theorem ec59007_951_1_2286 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 ec59007_951_1_1069 ec59007_951_1_19 ec59007_951_1_377 :=
  ec59007_951_1_1196 ec59007_951_1_19 ec59007_951_1_87 ec59007_951_1_377 ec59007_951_1_2008

private theorem ec59007_951_1_2295 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_151 ec59007_951_1_1170 :=
  ec59007_951_1_1493 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471

private theorem ec59007_951_1_2296 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_118 ec59007_951_1_1167 :=
  ec59007_951_1_1483 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473

private theorem ec59007_951_1_2337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 ec59007_951_1_37 ec59007_951_1_507 :=
  ec59007_951_1_1221 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051

private theorem ec59007_951_1_2344 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_534 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510

private theorem ec59007_951_1_2398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_110 (ec59007_951_1_1216 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p)

private theorem ec59007_951_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_144 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1348 p (nat_lit 1) (ec59007_951_1_242 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec59007_951_1_2184 p)

private theorem ec59007_951_1_2508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) ec59007_951_1_156 (ec59007_951_1_924 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1714 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_924 p) (ec59007_951_1_1715 p)

private theorem ec59007_951_1_2523 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_134 ec59007_951_1_894 :=
  ec59007_951_1_1739 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741

private theorem ec59007_951_1_2550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_134 (ec59007_951_1_949 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)

private theorem ec59007_951_1_2580 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_108 ec59007_951_1_891 :=
  ec59007_951_1_1445 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268

private theorem ec59007_951_1_2615 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 ec59007_951_1_29 ec59007_951_1_492 :=
  ec59007_951_1_1483 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296

private theorem ec59007_951_1_2618 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 ec59007_951_1_54 ec59007_951_1_621 :=
  ec59007_951_1_1493 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295

private theorem ec59007_951_1_2628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_930 p) (ec59007_951_1_194 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_929 p) (ec59007_951_1_930 p) ((ec59007_951_1_812 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_941 p) (ec59007_951_1_114 p) (ec59007_951_1_959 p) (ec59007_951_1_65 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_930 p) (ec59007_951_1_929 p) (ec59007_951_1_287 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_194 p) (ec59007_951_1_930 p) (ec59007_951_1_1076 p))

private theorem ec59007_951_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_227 ec59007_951_1_1395 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p)

private theorem ec59007_951_1_2657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) ec59007_951_1_27 ec59007_951_1_579 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1596 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)

private theorem ec59007_951_1_2670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_1587 p) ec59007_951_1_19 (ec59007_951_1_652 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1714 p ec59007_951_1_19 ec59007_951_1_98 (ec59007_951_1_652 p) (ec59007_951_1_2508 p)

private theorem ec59007_951_1_2672 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 ec59007_951_1_1624 ec59007_951_1_11 ec59007_951_1_538 :=
  ec59007_951_1_1739 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523

private theorem ec59007_951_1_2678 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 ec59007_951_1_66 ec59007_951_1_584 :=
  ec59007_951_1_1445 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580

private theorem ec59007_951_1_2687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec59007_951_1_246 (ec59007_951_1_1669 p) ec59007_951_1_11 ec59007_951_1_538 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1779 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)

private theorem ec59007_951_1_2713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1001) (nat_lit 1))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift_q842 Bool.false (ec59007_951_1_1112 p) (ec59007_951_1_194 p) Bool.false (nat_lit 1001) (nat_lit 1) (ec59007_951_1_1093 p) ((by decide +kernel))).1 (ec59007_951_1_2628 p)

private theorem ec59007_951_1_2741 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_369 (nat_lit 1)) :=
  ec59007_951_1_1446 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678

private theorem ec59007_951_1_2790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) ec59007_951_1_156 (ec59007_951_1_1926 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2231 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_1926 p) (ec59007_951_1_2232 p)

private theorem ec59007_951_1_2792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_140 ec59007_951_1_974 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p)

private theorem ec59007_951_1_2842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1342 p) (Nat.add ec59007_951_1_440 ec59007_951_1_413) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1342 p) (ec59007_951_1_431 p) (ec59007_951_1_975 p) ec59007_951_1_440 ec59007_951_1_413 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1342 p) (ec59007_951_1_242 p) ec59007_951_1_258 (nat_lit 6) (ec59007_951_1_1347 p (nat_lit 1) (ec59007_951_1_242 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28)) (ec59007_951_1_2184 p))) (ec59007_951_1_1348 p ec59007_951_1_30 (ec59007_951_1_975 p) (ec59007_951_1_636 p) (ec59007_951_1_1339 p)) (ec59007_951_1_817 p)

private theorem ec59007_951_1_2851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) ec59007_951_1_83 ec59007_951_1_533 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1960 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)

private theorem ec59007_951_1_2885 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_421 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1959 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_951_1_2851 p)

private theorem ec59007_951_1_2888 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec59007_951_1_256 (ec59007_951_1_2172 p) ec59007_951_1_19 (ec59007_951_1_1023 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2231 p ec59007_951_1_19 (ec59007_951_1_1570 p) (ec59007_951_1_1023 p) (ec59007_951_1_2790 p)

private theorem ec59007_951_1_2980 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)

private theorem ec59007_951_1_2981 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)

private theorem ec59007_951_1_2982 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1317 (ec59007_951_1_2975 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)

private theorem ec59007_951_1_2983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7427640235712282848893255564) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7427640235712282848893255564) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7427640235712282848893255564) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)

private theorem ec59007_951_1_2985 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2986 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2988 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2989 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2990 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2984 p)

private theorem ec59007_951_1_2994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1334 (ec59007_951_1_2976 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)

private theorem ec59007_951_1_2995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)

private theorem ec59007_951_1_2996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)

private theorem ec59007_951_1_2997 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 41712312) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 41712312) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 41712312) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)

private theorem ec59007_951_1_2999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3000 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3002 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3003 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3004 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3006 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2998 p)

private theorem ec59007_951_1_3011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) ec59007_951_1_1363 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_168)) (Nat.mul n ec59007_951_1_1363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p ec59007_951_1_168 ec59007_951_1_1363

private theorem ec59007_951_1_3016 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_910 ec59007_951_1_1440 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec59007_951_1_910) (Nat.mul n ec59007_951_1_1440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3001 p ec59007_951_1_910 ec59007_951_1_1440

private theorem ec59007_951_1_3019 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_102 p)) ec59007_951_1_1934 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec59007_951_1_102 p))) (Nat.mul n ec59007_951_1_1934) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p (ec59007_951_1_102 p) ec59007_951_1_1934

private theorem ec59007_951_1_3026 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec59007_951_1_117 ec59007_951_1_1173 (Nat.add ec59007_951_1_641 ec59007_951_1_914) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) (ec59007_951_1_200 ec59007_951_1_61) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1289) (ec59007_951_1_1290 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1289 ec59007_951_1_641 ec59007_951_1_914 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1289 ec59007_951_1_417 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1289 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1289) (ec59007_951_1_1285 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1289 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_394 ec59007_951_1_586 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1289 ec59007_951_1_168 ec59007_951_1_214 (nat_lit 69) (ec59007_951_1_1290 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec59007_951_1_2106)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1289 ec59007_951_1_910 ec59007_951_1_423 (nat_lit 100) (ec59007_951_1_1285 ec59007_951_1_61 ec59007_951_1_910 ec59007_951_1_521 ec59007_951_1_1284)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

private theorem ec59007_951_1_3059 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec59007_951_1_163 ec59007_951_1_1399 (Nat.add ec59007_951_1_646 ec59007_951_1_876) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (nat_lit 0) (ec59007_951_1_183 ec59007_951_1_22) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1523) (ec59007_951_1_1535 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1523 ec59007_951_1_646 ec59007_951_1_876 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1523 ec59007_951_1_429 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1523 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_219 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1523) (ec59007_951_1_1536 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1523 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec59007_951_1_168) ec59007_951_1_1158 ec59007_951_1_376 ec59007_951_1_393 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1523 ec59007_951_1_168 ec59007_951_1_217 (nat_lit 10000000000) (ec59007_951_1_1535 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec59007_951_1_2344)) (ec59007_951_1_1536 ec59007_951_1_22 ec59007_951_1_1158 ec59007_951_1_534 ec59007_951_1_1510) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec59007_951_1_1158 ec59007_951_1_168 Bool.false (nat_lit 10000000000) (nat_lit 0) ec59007_951_1_1072)))

private theorem ec59007_951_1_3063 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec59007_951_1_1158) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_104 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec59007_951_1_1158 (ec59007_951_1_104 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec59007_951_1_3059

private theorem ec59007_951_1_3064 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1158 (ec59007_951_1_104 p) ec59007_951_1_3059 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

private theorem ec59007_951_1_3067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_104 p) ec59007_951_1_103) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_811 p).1 (ec59007_951_1_3064 p)

private theorem ec59007_951_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_104 p) (ec59007_951_1_1 p) (ec59007_951_1_3064 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec59007_951_1_1 p) (ec59007_951_1_104 p) (ec59007_951_1_184 p))

private theorem ec59007_951_1_3070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec59007_951_1_1 p) ec59007_951_1_152) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_748 p).1 (ec59007_951_1_3068 p)

private theorem ec59007_951_1_3076 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_351 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_969 p) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (ec59007_951_1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 28) ec59007_951_1_144 (ec59007_951_1_1239 p) ec59007_951_1_1113 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_975 p) (nat_lit 0) ec59007_951_1_433 (ec59007_951_1_1359 p) (ec59007_951_1_2186 p) (nat_lit 0) ((by decide +kernel)) Bool.false (ec59007_951_1_1817 p Bool.false Bool.false (ec59007_951_1_1499 p Bool.false (nat_lit 5) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1342 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_242 p) (nat_lit 0) ec59007_951_1_210 (ec59007_951_1_1364 p) (ec59007_951_1_2481 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_984 p) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_922 p) (ec59007_951_1_984 p) (ec59007_951_1_747 p) (ec59007_951_1_1705 p)) (ec59007_951_1_1467 p)))) (ec59007_951_1_2842 p))) (ec59007_951_1_2009 p)) (ec59007_951_1_1925 p)

private theorem ec59007_951_1_3135 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1408 (ec59007_951_1_3118 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 725355491768777505309097984) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 725355491768777505309097984) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 725355491768777505309097984) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)

private theorem ec59007_951_1_3141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_3137 p)

private theorem ec59007_951_1_3180 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1293 (ec59007_951_1_2968 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1293 (ec59007_951_1_102 p) (ec59007_951_1_2968 p) (ec59007_951_1_2982 p)

private theorem ec59007_951_1_3181 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_102 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1293 (ec59007_951_1_102 p) (ec59007_951_1_2968 p) (ec59007_951_1_2982 p)

private theorem ec59007_951_1_3182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1293) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1293 (ec59007_951_1_102 p) (ec59007_951_1_2968 p) (ec59007_951_1_2982 p)

private theorem ec59007_951_1_3183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1309 (ec59007_951_1_2971 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1309 (ec59007_951_1_102 p) (ec59007_951_1_2971 p) (ec59007_951_1_2994 p)

private theorem ec59007_951_1_3184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1254 p).1 ((ec59007_951_1_745 p).1 (ec59007_951_1_3068 p)) (ec59007_951_1_3070 p)

private theorem ec59007_951_1_3185 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_897 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_897 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1281 p).2.2.2.2.2.2.1 (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3186 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_1112 p) (ec59007_951_1_895 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1112 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_895 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1426 p).2.2.2.2.2.2.2.2.2.2.1 ((ec59007_951_1_1426 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 4008) ec59007_951_1_146 (ec59007_951_1_1337 p) (Nat.add ec59007_951_1_648 ec59007_951_1_865) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1112 p) (nat_lit 0) (ec59007_951_1_193 ec59007_951_1_55) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1457 p)) (ec59007_951_1_1439 p ec59007_951_1_55 (ec59007_951_1_1112 p) (ec59007_951_1_594 p) (ec59007_951_1_1432 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1457 p) ec59007_951_1_648 ec59007_951_1_865 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1457 p) ec59007_951_1_465 Bool.true (nat_lit 1000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1457 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_194 p) (nat_lit 0) ec59007_951_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1457 p)) (ec59007_951_1_1443 p (nat_lit 1) (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4008)) (ec59007_951_1_2282 p)) (ec59007_951_1_2628 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1001) (ec59007_951_1_194 p)) (ec59007_951_1_1112 p) ec59007_951_1_395 ec59007_951_1_416 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1457 p) (ec59007_951_1_194 p) ec59007_951_1_233 (nat_lit 1001) (ec59007_951_1_1439 p (nat_lit 1) (ec59007_951_1_194 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4008)) (ec59007_951_1_2282 p))) (ec59007_951_1_1443 p ec59007_951_1_55 (ec59007_951_1_1112 p) (ec59007_951_1_594 p) (ec59007_951_1_1432 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec59007_951_1_1112 p) (ec59007_951_1_194 p) Bool.false (nat_lit 1001) (nat_lit 0) (ec59007_951_1_1093 p))))) (ec59007_951_1_3070 p))

private theorem ec59007_951_1_3187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1448 p).1 (ec59007_951_1_2628 p) (ec59007_951_1_3184 p)

private theorem ec59007_951_1_3188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_194 p) (ec59007_951_1_1333 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_194 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1333 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1485 p).2.2.2.2.2.2.1 (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1667 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3187 p)

private theorem ec59007_951_1_3190 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_1551 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_167 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1551 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_1686 p).2.2.2.2.2.2.1 (ec59007_951_1_3189 p)

private theorem ec59007_951_1_3192 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1266 (ec59007_951_1_2958 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1266 (ec59007_951_1_927 p) (ec59007_951_1_2958 p) (ec59007_951_1_3180 p)

private theorem ec59007_951_1_3193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1265 (ec59007_951_1_2960 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1265 (ec59007_951_1_927 p) (ec59007_951_1_2960 p) (ec59007_951_1_3183 p)

private theorem ec59007_951_1_3198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1383 (ec59007_951_1_3113 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1383 (ec59007_951_1_975 p) (ec59007_951_1_3113 p) (ec59007_951_1_3138 p)

private theorem ec59007_951_1_3201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1230 (ec59007_951_1_2952 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1230 (ec59007_951_1_922 p) (ec59007_951_1_2952 p) (ec59007_951_1_3192 p)

private theorem ec59007_951_1_3202 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1233 (ec59007_951_1_2928 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1233 (ec59007_951_1_1755 p) (ec59007_951_1_2928 p) (ec59007_951_1_3193 p)

private theorem ec59007_951_1_3203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_102 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_243 p) (ec59007_951_1_102 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_1181 (ec59007_951_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 ec59007_951_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48) ec59007_951_1_235 ec59007_951_1_1065 (Nat.add ec59007_951_1_855 ec59007_951_1_1386) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_90 (nat_lit 0) (ec59007_951_1_326 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1179) (ec59007_951_1_1194 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1202 ec59007_951_1_855 ec59007_951_1_1386 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1179 ec59007_951_1_785 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_97 (nat_lit 0) ec59007_951_1_734 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_3026 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_97 ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))) (ec59007_951_1_1202 ec59007_951_1_733 ec59007_951_1_1166 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1179 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) ec59007_951_1_547 ec59007_951_1_1209 (ec59007_951_1_1183 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 44) ec59007_951_1_150 ec59007_951_1_853 (Nat.add ec59007_951_1_751 ec59007_951_1_868) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_94 (nat_lit 0) (ec59007_951_1_177 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1009) (ec59007_951_1_1006 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1009 ec59007_951_1_751 ec59007_951_1_868 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1009 ec59007_951_1_508 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1009 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) ec59007_951_1_443 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1009) (ec59007_951_1_988 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3400) ec59007_951_1_148 ec59007_951_1_1151 (Nat.add ec59007_951_1_637 ec59007_951_1_916) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_92 (nat_lit 0) (ec59007_951_1_209 ec59007_951_1_45) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1253) (ec59007_951_1_1245 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1253 ec59007_951_1_637 ec59007_951_1_916 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1253 ec59007_951_1_447 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1253 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) ec59007_951_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1253) (ec59007_951_1_1258 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089) ec59007_951_1_3026)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1253 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_452 ec59007_951_1_589 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1253 ec59007_951_1_910 ec59007_951_1_267 (nat_lit 594) (ec59007_951_1_1245 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400)) ec59007_951_1_2089)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1253 ec59007_951_1_92 ec59007_951_1_408 (nat_lit 256) (ec59007_951_1_1258 ec59007_951_1_45 ec59007_951_1_92 ec59007_951_1_1014 ec59007_951_1_1247)) ec59007_951_1_649))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1009 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_569 ec59007_951_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1009 ec59007_951_1_92 ec59007_951_1_459 (nat_lit 10) (ec59007_951_1_1006 ec59007_951_1_68 ec59007_951_1_92 ec59007_951_1_398 ec59007_951_1_1003)) (ec59007_951_1_988 (nat_lit 1) ec59007_951_1_94 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec59007_951_1_1648) ec59007_951_1_286))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1179 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1025 ec59007_951_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1179 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_787 ec59007_951_1_512 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1179 ec59007_951_1_97 ec59007_951_1_693 (nat_lit 10) (ec59007_951_1_1194 ec59007_951_1_107 ec59007_951_1_97 ec59007_951_1_858 ec59007_951_1_1190)) (ec59007_951_1_1194 ec59007_951_1_75 ec59007_951_1_94 ec59007_951_1_397 ec59007_951_1_2014)) (ec59007_951_1_1183 (nat_lit 1) ec59007_951_1_90 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48)) ec59007_951_1_2285) ec59007_951_1_647)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec59007_951_1_1181 ec59007_951_1_90 ec59007_951_1_1687)) (ec59007_951_1_3063 p)) (ec59007_951_1_1062 p)

private theorem ec59007_951_1_3204 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec59007_951_1_167 p) (ec59007_951_1_102 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec59007_951_1_691 p).1 (ec59007_951_1_1576 p) (ec59007_951_1_3203 p)

private theorem ec59007_951_1_3207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1212 (ec59007_951_1_2915 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1212 (ec59007_951_1_1755 p) (ec59007_951_1_2915 p) (ec59007_951_1_3201 p)

private theorem ec59007_951_1_3208 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1199 (ec59007_951_1_2916 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1199 ec59007_951_1_92 (ec59007_951_1_2916 p) (ec59007_951_1_3202 p)

private theorem ec59007_951_1_3210 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1442 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) (Bool.or Bool.true Bool.true) :=
  ec59007_951_1_1460 ec59007_951_1_1160 ec59007_951_1_1887 Bool.true Bool.true (ec59007_951_1_1463 ec59007_951_1_1124 Bool.true (nat_lit 12799) (ec59007_951_1_1461 ec59007_951_1_327 ec59007_951_1_186 ec59007_951_1_738 ec59007_951_1_860 (ec59007_951_1_1721 (nat_lit 69) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_97 ec59007_951_1_824 (nat_lit 100) (ec59007_951_1_1453 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec59007_951_1_239 ec59007_951_1_1338 (Nat.add ec59007_951_1_998 ec59007_951_1_1052) ec59007_951_1_327 ec59007_951_1_186 (Nat.mul (nat_lit 69) ec59007_951_1_383) (Nat.mul (nat_lit 100) ec59007_951_1_722) (ec59007_951_1_1508 ec59007_951_1_168 ec59007_951_1_383 (nat_lit 69) (ec59007_951_1_1484 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1498 ec59007_951_1_97 ec59007_951_1_722 (nat_lit 100) (ec59007_951_1_1490 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1469 ec59007_951_1_998 ec59007_951_1_1052 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1469 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_500 ec59007_951_1_702 (ec59007_951_1_1498 ec59007_951_1_168 ec59007_951_1_438 (nat_lit 69) (ec59007_951_1_1490 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec59007_951_1_2615)) (ec59007_951_1_1508 ec59007_951_1_910 ec59007_951_1_595 (nat_lit 100) (ec59007_951_1_1484 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1469 ec59007_951_1_999 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1469 ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_555 ec59007_951_1_717 (ec59007_951_1_1490 ec59007_951_1_29 ec59007_951_1_910 ec59007_951_1_492 ec59007_951_1_2296) (ec59007_951_1_1484 ec59007_951_1_118 ec59007_951_1_97 ec59007_951_1_1167 ec59007_951_1_1473) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec59007_951_1_1460 ec59007_951_1_1135 ec59007_951_1_1402 Bool.true Bool.false (ec59007_951_1_1463 ec59007_951_1_1092 Bool.true (nat_lit 99) (ec59007_951_1_1461 ec59007_951_1_318 ec59007_951_1_199 ec59007_951_1_701 ec59007_951_1_838 (ec59007_951_1_1721 (nat_lit 20493) ec59007_951_1_2741) (ec59007_951_1_1464 ec59007_951_1_94 ec59007_951_1_804 (nat_lit 1280) (ec59007_951_1_1453 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec59007_951_1_260 ec59007_951_1_1090 (Nat.add ec59007_951_1_1080 ec59007_951_1_1084) ec59007_951_1_318 ec59007_951_1_199 (Nat.mul (nat_lit 20493) ec59007_951_1_382) (Nat.mul (nat_lit 1280) ec59007_951_1_624) (ec59007_951_1_1235 ec59007_951_1_168 ec59007_951_1_382 (nat_lit 20493) (ec59007_951_1_1218 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1228 ec59007_951_1_94 ec59007_951_1_624 (nat_lit 1280) (ec59007_951_1_1217 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1224 ec59007_951_1_1080 ec59007_951_1_1084 Bool.true Bool.false (ec59007_951_1_1227 ec59007_951_1_1027 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1224 ec59007_951_1_318 ec59007_951_1_196 ec59007_951_1_564 ec59007_951_1_777 (ec59007_951_1_1228 ec59007_951_1_168 ec59007_951_1_448 (nat_lit 20493) (ec59007_951_1_1217 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec59007_951_1_2337)) (ec59007_951_1_1235 ec59007_951_1_92 ec59007_951_1_696 (nat_lit 12800) (ec59007_951_1_1218 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec59007_951_1_279 ec59007_951_1_1346 (Nat.add ec59007_951_1_1044 ec59007_951_1_1109) ec59007_951_1_318 ec59007_951_1_196 (Nat.mul (nat_lit 20493) ec59007_951_1_388) (Nat.mul (nat_lit 12800) ec59007_951_1_664) (ec59007_951_1_1502 ec59007_951_1_168 ec59007_951_1_388 (nat_lit 20493) (ec59007_951_1_1478 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1505 ec59007_951_1_92 ec59007_951_1_664 (nat_lit 12800) (ec59007_951_1_1470 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1488 ec59007_951_1_1044 ec59007_951_1_1109 Bool.true Bool.false (ec59007_951_1_1504 ec59007_951_1_997 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1488 ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_613 ec59007_951_1_690 (ec59007_951_1_1505 ec59007_951_1_168 ec59007_951_1_462 (nat_lit 69) (ec59007_951_1_1470 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec59007_951_1_2618)) (ec59007_951_1_1502 ec59007_951_1_910 ec59007_951_1_622 (nat_lit 100) (ec59007_951_1_1478 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec59007_951_1_1504 ec59007_951_1_1056 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1488 ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_713 ec59007_951_1_794 (ec59007_951_1_1505 ec59007_951_1_910 ec59007_951_1_522 (nat_lit 594) (ec59007_951_1_1470 ec59007_951_1_54 ec59007_951_1_910 ec59007_951_1_621 ec59007_951_1_2295)) (ec59007_951_1_1502 ec59007_951_1_92 ec59007_951_1_698 (nat_lit 256) (ec59007_951_1_1478 ec59007_951_1_151 ec59007_951_1_92 ec59007_951_1_1170 ec59007_951_1_1471)) ec59007_951_1_649)))))) (ec59007_951_1_1227 ec59007_951_1_1021 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1224 ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_776 ec59007_951_1_607 (ec59007_951_1_1228 ec59007_951_1_92 ec59007_951_1_725 (nat_lit 10) (ec59007_951_1_1217 ec59007_951_1_161 ec59007_951_1_92 ec59007_951_1_898 ec59007_951_1_1220)) (ec59007_951_1_1218 ec59007_951_1_37 ec59007_951_1_94 ec59007_951_1_507 ec59007_951_1_2051) ec59007_951_1_286)))))) (ec59007_951_1_1463 ec59007_951_1_1358 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1442 ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_1149 ec59007_951_1_679 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1442 ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_883 ec59007_951_1_763 (ec59007_951_1_1465 ec59007_951_1_97 ec59007_951_1_833 (nat_lit 10) (ec59007_951_1_1446 ec59007_951_1_245 ec59007_951_1_97 ec59007_951_1_1103 ec59007_951_1_1456)) (ec59007_951_1_1446 ec59007_951_1_108 ec59007_951_1_94 ec59007_951_1_891 ec59007_951_1_2268)) (ec59007_951_1_1453 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580) ec59007_951_1_647)))

private theorem ec59007_951_1_3212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add (nat_lit 0) ec59007_951_1_399) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_2234 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_926 p) (nat_lit 0) ec59007_951_1_399 (ec59007_951_1_2237 p) (ec59007_951_1_2235 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2888 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 804) ec59007_951_1_133 (ec59007_951_1_1178 p) (Nat.add ec59007_951_1_755 ec59007_951_1_877) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_926 p) (nat_lit 0) (ec59007_951_1_190 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1269 p)) (ec59007_951_1_1287 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec59007_951_1_2107 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1269 p) ec59007_951_1_755 ec59007_951_1_877 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1269 p) ec59007_951_1_604 Bool.true (nat_lit 199) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1269 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_102 p) (nat_lit 0) ec59007_951_1_427 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1269 p)) (ec59007_951_1_1277 p ec59007_951_1_28 (ec59007_951_1_102 p) (ec59007_951_1_1035 p) (ec59007_951_1_1276 p)) (ec59007_951_1_3203 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1269 p) (ec59007_951_1_225 p) (ec59007_951_1_926 p) ec59007_951_1_499 ec59007_951_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec59007_951_1_1269 p) (ec59007_951_1_102 p) ec59007_951_1_371 (nat_lit 200) (ec59007_951_1_1287 p ec59007_951_1_28 (ec59007_951_1_102 p) (ec59007_951_1_1035 p) (ec59007_951_1_1276 p))) (ec59007_951_1_1277 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 804)) (ec59007_951_1_2107 p)) (ec59007_951_1_758 p)))))

private theorem ec59007_951_1_3213 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_92)) (Nat.mul (nat_lit 10) ec59007_951_1_1878) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_92 ec59007_951_1_1878 (nat_lit 10) (ec59007_951_1_2997 p ec59007_951_1_1199 ec59007_951_1_92 (ec59007_951_1_2916 p) (ec59007_951_1_3202 p))

private theorem ec59007_951_1_3214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_92) (Nat.mul (nat_lit 256) ec59007_951_1_1892) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3001 p ec59007_951_1_92 ec59007_951_1_1892 (nat_lit 256) (ec59007_951_1_2996 p ec59007_951_1_1199 ec59007_951_1_92 (ec59007_951_1_2916 p) (ec59007_951_1_3202 p))

private theorem ec59007_951_1_3215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) ec59007_951_1_1147 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add ec59007_951_1_599 ec59007_951_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2239 p ec59007_951_1_599 ec59007_951_1_1147 Bool.false Bool.false (ec59007_951_1_3212 p)

private theorem ec59007_951_1_3224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1354 (ec59007_951_1_3110 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1354 (ec59007_951_1_242 p) (ec59007_951_1_3110 p) (ec59007_951_1_3198 p)

private theorem ec59007_951_1_3226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_927 p) (ec59007_951_1_255 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1955 ec59007_951_1_1917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_255 p) (ec59007_951_1_927 p) ec59007_951_1_1955 ec59007_951_1_1917 (ec59007_951_1_3019 p (nat_lit 20) (ec59007_951_1_3181 p)) (ec59007_951_1_2981 p ec59007_951_1_1266 (ec59007_951_1_927 p) (ec59007_951_1_2958 p) (ec59007_951_1_3180 p))

private theorem ec59007_951_1_3227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1955 ec59007_951_1_1917) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3226 p (ec59007_951_1_757 p)

private theorem ec59007_951_1_3231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1168 (ec59007_951_1_2895 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1168 (ec59007_951_1_975 p) (ec59007_951_1_2895 p) (ec59007_951_1_3207 p)

private theorem ec59007_951_1_3232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_975 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1168 (ec59007_951_1_975 p) (ec59007_951_1_2895 p) (ec59007_951_1_3207 p)

private theorem ec59007_951_1_3233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1168) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1168 (ec59007_951_1_975 p) (ec59007_951_1_2895 p) (ec59007_951_1_3207 p)

private theorem ec59007_951_1_3234 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_195 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec59007_951_1_369 ec59007_951_1_1283 (Nat.add ec59007_951_1_1160 ec59007_951_1_1887) ec59007_951_1_290 ec59007_951_1_195 (Nat.mul (nat_lit 5865) ec59007_951_1_505) (Nat.mul (nat_lit 256) ec59007_951_1_681) (ec59007_951_1_1464 ec59007_951_1_168 ec59007_951_1_505 (nat_lit 5865) (ec59007_951_1_1453 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec59007_951_1_2678)) (ec59007_951_1_1465 ec59007_951_1_90 ec59007_951_1_681 (nat_lit 256) (ec59007_951_1_1446 ec59007_951_1_66 ec59007_951_1_90 ec59007_951_1_584 ec59007_951_1_2580)) (nat_lit 499) ((by decide +kernel)) ec59007_951_1_3210

private theorem ec59007_951_1_3235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1707 p) (Nat.add ec59007_951_1_599 ec59007_951_1_1349) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1717 p ec59007_951_1_599 ec59007_951_1_1349 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1707 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_351 p) (nat_lit 0) ec59007_951_1_399 (ec59007_951_1_1727 p) (ec59007_951_1_1708 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2670 p)) (ec59007_951_1_3076 p)) (ec59007_951_1_1717 p ec59007_951_1_739 ec59007_951_1_1146 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1707 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_98 (nat_lit 0) ec59007_951_1_519 (ec59007_951_1_1727 p) (ec59007_951_1_1708 p ec59007_951_1_19 ec59007_951_1_98 (ec59007_951_1_652 p) (ec59007_951_1_2508 p)) (ec59007_951_1_435 ec59007_951_1_1069 (ec59007_951_1_750 ec59007_951_1_1418) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_98 (nat_lit 0) ec59007_951_1_442 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1193) (ec59007_951_1_1195 (nat_lit 1) ec59007_951_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec59007_951_1_2286) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_1215 ec59007_951_1_739 ec59007_951_1_1418 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1193 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_87 (nat_lit 0) ec59007_951_1_519 ec59007_951_1_1210 (ec59007_951_1_1180 ec59007_951_1_19 ec59007_951_1_87 ec59007_951_1_377 ec59007_951_1_2008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 3896) ec59007_951_1_106 ec59007_951_1_1136 (Nat.add ec59007_951_1_638 ec59007_951_1_901) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_87 (nat_lit 0) (ec59007_951_1_179 ec59007_951_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1249) (ec59007_951_1_1248 ec59007_951_1_42 ec59007_951_1_87 ec59007_951_1_1012 ec59007_951_1_1246) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1249 ec59007_951_1_638 ec59007_951_1_901 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1249 ec59007_951_1_456 Bool.true (nat_lit 717) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1249 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) ec59007_951_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1249) (ec59007_951_1_1251 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3896)) ec59007_951_1_2090) ec59007_951_1_3026)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1249 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 718) ec59007_951_1_910) ec59007_951_1_176 ec59007_951_1_390 ec59007_951_1_629 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1249 ec59007_951_1_910 ec59007_951_1_277 (nat_lit 718) (ec59007_951_1_1248 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3896)) ec59007_951_1_2090)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1249 ec59007_951_1_87 ec59007_951_1_453 (nat_lit 256) (ec59007_951_1_1251 ec59007_951_1_42 ec59007_951_1_87 ec59007_951_1_1012 ec59007_951_1_1246)) ec59007_951_1_639.1)))) (ec59007_951_1_1215 ec59007_951_1_764 ec59007_951_1_1177 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1193 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_95 (nat_lit 0) ec59007_951_1_731 ec59007_951_1_1210 (ec59007_951_1_1180 ec59007_951_1_156 ec59007_951_1_95 ec59007_951_1_856 ec59007_951_1_1191) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 8352) ec59007_951_1_132 ec59007_951_1_1141 (Nat.add ec59007_951_1_632 ec59007_951_1_909) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_95 (nat_lit 0) (ec59007_951_1_171 ec59007_951_1_44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec59007_951_1_1242) (ec59007_951_1_1244 ec59007_951_1_44 ec59007_951_1_95 ec59007_951_1_1011 ec59007_951_1_1250) (nat_lit 255) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1242 ec59007_951_1_632 ec59007_951_1_909 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1242 ec59007_951_1_446 Bool.true (nat_lit 1831) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1242 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_910 (nat_lit 0) ec59007_951_1_259 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec59007_951_1_1242) (ec59007_951_1_1257 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8352)) ec59007_951_1_2088) ec59007_951_1_3026)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec59007_951_1_1242 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1832) ec59007_951_1_910) ec59007_951_1_201 ec59007_951_1_392 ec59007_951_1_614 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1242 ec59007_951_1_910 ec59007_951_1_249 (nat_lit 1832) (ec59007_951_1_1244 (nat_lit 1) ec59007_951_1_910 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8352)) ec59007_951_1_2088)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec59007_951_1_1242 ec59007_951_1_95 ec59007_951_1_410 (nat_lit 256) (ec59007_951_1_1257 ec59007_951_1_44 ec59007_951_1_95 ec59007_951_1_1011 ec59007_951_1_1250)) ec59007_951_1_642.1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1193 ec59007_951_1_598 ec59007_951_1_98 ec59007_951_1_1024 ec59007_951_1_399 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec59007_951_1_1193 ec59007_951_1_197 ec59007_951_1_95 ec59007_951_1_721 ec59007_951_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec59007_951_1_1193 ec59007_951_1_87 ec59007_951_1_554 (nat_lit 1) (ec59007_951_1_1195 ec59007_951_1_19 ec59007_951_1_87 ec59007_951_1_377 ec59007_951_1_2008)) (ec59007_951_1_1195 ec59007_951_1_156 ec59007_951_1_95 ec59007_951_1_856 ec59007_951_1_1191)) (ec59007_951_1_1180 (nat_lit 1) ec59007_951_1_98 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec59007_951_1_2286) ec59007_951_1_643))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1707 p) (ec59007_951_1_694 p) (ec59007_951_1_1133 p) ec59007_951_1_900 ec59007_951_1_731 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_1707 p) (ec59007_951_1_351 p) ec59007_951_1_98 ec59007_951_1_442 ec59007_951_1_554 (ec59007_951_1_1709 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2670 p)) (ec59007_951_1_1709 p ec59007_951_1_19 ec59007_951_1_98 (ec59007_951_1_652 p) (ec59007_951_1_2508 p))) (ec59007_951_1_1708 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_924 p) (ec59007_951_1_1715 p)) (ec59007_951_1_2713 p)))

private theorem ec59007_951_1_3236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_927 p) (ec59007_951_1_255 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1949 ec59007_951_1_1920) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p (ec59007_951_1_255 p) (ec59007_951_1_927 p) ec59007_951_1_1949 ec59007_951_1_1920 (ec59007_951_1_2999 p (ec59007_951_1_102 p) ec59007_951_1_1933 (nat_lit 20) (ec59007_951_1_2997 p ec59007_951_1_1309 (ec59007_951_1_102 p) (ec59007_951_1_2971 p) (ec59007_951_1_2994 p))) (ec59007_951_1_2996 p ec59007_951_1_1265 (ec59007_951_1_927 p) (ec59007_951_1_2960 p) (ec59007_951_1_3183 p))

private theorem ec59007_951_1_3238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1949 ec59007_951_1_1920) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3236 p (ec59007_951_1_757 p)

private theorem ec59007_951_1_3240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1171 (ec59007_951_1_2908 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1171 ec59007_951_1_94 (ec59007_951_1_2908 p) (ec59007_951_1_3208 p)

private theorem ec59007_951_1_3241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1171 ec59007_951_1_94 (ec59007_951_1_2908 p) (ec59007_951_1_3208 p)

private theorem ec59007_951_1_3242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1171) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1171 ec59007_951_1_94 (ec59007_951_1_2908 p) (ec59007_951_1_3208 p)

private theorem ec59007_951_1_3245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_435 (ec59007_951_1_1587 p) (ec59007_951_1_644 ec59007_951_1_1349) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1133 p) (nat_lit 0) ec59007_951_1_684 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1707 p)) (ec59007_951_1_1709 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_924 p) (ec59007_951_1_1715 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3235 p)

private theorem ec59007_951_1_3246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_94 ec59007_951_1_1872 → @Eq Real ec59007_951_1_94 ec59007_951_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1905 ec59007_951_1_1872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_1905 ec59007_951_1_1872 (ec59007_951_1_3213 p)

private theorem ec59007_951_1_3250 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_502 ec59007_951_1_737) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1745 ec59007_951_1_290 ec59007_951_1_195 ec59007_951_1_502 ec59007_951_1_737 (ec59007_951_1_1760 ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1742 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1757 ec59007_951_1_90 ec59007_951_1_516 (nat_lit 256) (ec59007_951_1_1743 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523)) ec59007_951_1_3234

private theorem ec59007_951_1_3251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 ec59007_951_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec59007_951_1_1745 ec59007_951_1_983 ec59007_951_1_1049 Bool.true Bool.false ec59007_951_1_3250

private theorem ec59007_951_1_3252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2452) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2452 Bool.false (nat_lit 16777215) (ec59007_951_1_3227 p)

private theorem ec59007_951_1_3253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add (nat_lit 0) ec59007_951_1_731) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_2234 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1133 p) (nat_lit 0) ec59007_951_1_731 (ec59007_951_1_2237 p) (ec59007_951_1_2235 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_1926 p) (ec59007_951_1_2232 p)) (ec59007_951_1_3245 p)

private theorem ec59007_951_1_3254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_969 p) ec59007_951_1_1580 → @Eq Real (ec59007_951_1_969 p) (ec59007_951_1_975 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1867 ec59007_951_1_1580) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_975 p) (ec59007_951_1_969 p) ec59007_951_1_1867 ec59007_951_1_1580 (ec59007_951_1_3233 p)

private theorem ec59007_951_1_3255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2450) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2450 Bool.false (nat_lit 6399) (ec59007_951_1_3238 p)

private theorem ec59007_951_1_3259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) ec59007_951_1_1320 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add ec59007_951_1_764 ec59007_951_1_1320) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2239 p ec59007_951_1_764 ec59007_951_1_1320 Bool.true Bool.false (ec59007_951_1_3253 p)

private theorem ec59007_951_1_3260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_984 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1144 (ec59007_951_1_984 p) (ec59007_951_1_2880 p) (ec59007_951_1_3231 p)

private theorem ec59007_951_1_3261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1144) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1144 (ec59007_951_1_984 p) (ec59007_951_1_2880 p) (ec59007_951_1_3231 p)

private theorem ec59007_951_1_3262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1144 (ec59007_951_1_2880 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1144 (ec59007_951_1_984 p) (ec59007_951_1_2880 p) (ec59007_951_1_3231 p)

private theorem ec59007_951_1_3263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1137 (ec59007_951_1_2886 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1137 (ec59007_951_1_1352 p) (ec59007_951_1_2886 p) (ec59007_951_1_3240 p)

private theorem ec59007_951_1_3264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1352 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1137 (ec59007_951_1_1352 p) (ec59007_951_1_2886 p) (ec59007_951_1_3240 p)

private theorem ec59007_951_1_3265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_1352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1137 (ec59007_951_1_1352 p) (ec59007_951_1_2886 p) (ec59007_951_1_3240 p)

private theorem ec59007_951_1_3266 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec59007_951_1_1745 (Nat.add ec59007_951_1_983 ec59007_951_1_1049) (Bool.or Bool.true Bool.false) :=
  ec59007_951_1_3251 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec59007_951_1_1745 ec59007_951_1_994 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec59007_951_1_1745 ec59007_951_1_90 ec59007_951_1_1181 ec59007_951_1_515 ec59007_951_1_715 (ec59007_951_1_1742 ec59007_951_1_11 ec59007_951_1_90 ec59007_951_1_538 ec59007_951_1_2523) (ec59007_951_1_1743 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741) ec59007_951_1_1687))

private theorem ec59007_951_1_3276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2084 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2469 ec59007_951_1_2084) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2469 ec59007_951_1_2084 Bool.false Bool.false (ec59007_951_1_3252 p)

private theorem ec59007_951_1_3277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2650 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2470 ec59007_951_1_2650) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2470 ec59007_951_1_2650 Bool.false Bool.false (ec59007_951_1_3255 p)

private theorem ec59007_951_1_3279 :
    @LT.lt Real Real.instLT ec59007_951_1_290 ec59007_951_1_1219 :=
  ec59007_951_1_463 ec59007_951_1_1624 ec59007_951_1_1431 ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_606 ec59007_951_1_810 (ec59007_951_1_1757 ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1743 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec59007_951_1_2672)) (ec59007_951_1_1760 ec59007_951_1_1181 ec59007_951_1_699 (nat_lit 256) (ec59007_951_1_1742 ec59007_951_1_134 ec59007_951_1_1181 ec59007_951_1_894 ec59007_951_1_1741)) (nat_lit 0) ((by decide +kernel)) ec59007_951_1_3266

private theorem ec59007_951_1_3283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_242 p) ec59007_951_1_1746 → @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1844 ec59007_951_1_1746) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2985 p (ec59007_951_1_984 p) (ec59007_951_1_242 p) ec59007_951_1_1844 ec59007_951_1_1746 (ec59007_951_1_3260 p)

private theorem ec59007_951_1_3284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1131 (ec59007_951_1_2869 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1131 ec59007_951_1_92 (ec59007_951_1_2869 p) (ec59007_951_1_3262 p)

private theorem ec59007_951_1_3285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_92 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1131 ec59007_951_1_92 (ec59007_951_1_2869 p) (ec59007_951_1_3262 p)

private theorem ec59007_951_1_3286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_92) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1131 ec59007_951_1_92 (ec59007_951_1_2869 p) (ec59007_951_1_3262 p)

private theorem ec59007_951_1_3288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1128 (ec59007_951_1_2854 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1128 (ec59007_951_1_1578 p) (ec59007_951_1_2854 p) (ec59007_951_1_3263 p)

private theorem ec59007_951_1_3289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1128 (ec59007_951_1_1578 p) (ec59007_951_1_2854 p) (ec59007_951_1_3263 p)

private theorem ec59007_951_1_3290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_1578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1128 (ec59007_951_1_1578 p) (ec59007_951_1_2854 p) (ec59007_951_1_3263 p)

private theorem ec59007_951_1_3294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_502 ec59007_951_1_784) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1780 p) ec59007_951_1_290 ec59007_951_1_1219 ec59007_951_1_502 ec59007_951_1_784 (ec59007_951_1_1790 p ec59007_951_1_168 ec59007_951_1_374 (nat_lit 5865) (ec59007_951_1_1783 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1789 p ec59007_951_1_1181 ec59007_951_1_715 (nat_lit 256) (ec59007_951_1_1771 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p))) ec59007_951_1_3279

private theorem ec59007_951_1_3299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) ec59007_951_1_1054 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1780 p) ec59007_951_1_1038 ec59007_951_1_1054 Bool.true Bool.false (ec59007_951_1_3294 p)

private theorem ec59007_951_1_3301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1323 (ec59007_951_1_3104 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1323 (ec59007_951_1_942 p) (ec59007_951_1_3104 p) (ec59007_951_1_3224 p)

private theorem ec59007_951_1_3307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_92) (Nat.mul (nat_lit 256) ec59007_951_1_1829) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2987 p ec59007_951_1_92 ec59007_951_1_1829 (nat_lit 256) (ec59007_951_1_3285 p)

private theorem ec59007_951_1_3308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_92)) (Nat.mul (nat_lit 10) ec59007_951_1_1825) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p ec59007_951_1_92 ec59007_951_1_1825 (nat_lit 10) (ec59007_951_1_3286 p)

private theorem ec59007_951_1_3317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_94) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1088) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1088 ec59007_951_1_94 (ec59007_951_1_2853 p) (ec59007_951_1_3284 p)

private theorem ec59007_951_1_3318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1088 (ec59007_951_1_2853 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1088 ec59007_951_1_94 (ec59007_951_1_2853 p) (ec59007_951_1_3284 p)

private theorem ec59007_951_1_3319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_94 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1088) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1088 ec59007_951_1_94 (ec59007_951_1_2853 p) (ec59007_951_1_3284 p)

private theorem ec59007_951_1_3320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1107 (ec59007_951_1_2844 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1107 ec59007_951_1_90 (ec59007_951_1_2844 p) (ec59007_951_1_3288 p)

private theorem ec59007_951_1_3321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1107 ec59007_951_1_90 (ec59007_951_1_2844 p) (ec59007_951_1_3288 p)

private theorem ec59007_951_1_3322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1107 ec59007_951_1_90 (ec59007_951_1_2844 p) (ec59007_951_1_3288 p)

private theorem ec59007_951_1_3323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add ec59007_951_1_599 ec59007_951_1_1147) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3215 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_2234 p) (ec59007_951_1_1487 p) (ec59007_951_1_1570 p) ec59007_951_1_955 ec59007_951_1_519 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec59007_951_1_2234 p) (ec59007_951_1_1133 p) (ec59007_951_1_926 p) ec59007_951_1_684 ec59007_951_1_442 (ec59007_951_1_2233 p ec59007_951_1_156 (ec59007_951_1_1133 p) (ec59007_951_1_1926 p) (ec59007_951_1_2232 p)) (ec59007_951_1_2233 p (nat_lit 1) (ec59007_951_1_926 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec59007_951_1_2888 p))) (ec59007_951_1_2235 p ec59007_951_1_19 (ec59007_951_1_1570 p) (ec59007_951_1_1023 p) (ec59007_951_1_2790 p)) (ec59007_951_1_3186 p))

private theorem ec59007_951_1_3324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_94 ec59007_951_1_1799 → @Eq Real ec59007_951_1_94 ec59007_951_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1854 ec59007_951_1_1799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p ec59007_951_1_181 ec59007_951_1_94 ec59007_951_1_1854 ec59007_951_1_1799 (ec59007_951_1_3308 p)

private theorem ec59007_951_1_3334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1780 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3299 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec59007_951_1_1780 p) ec59007_951_1_1008 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1780 p) ec59007_951_1_1181 (ec59007_951_1_243 p) ec59007_951_1_699 ec59007_951_1_516 (ec59007_951_1_1783 p ec59007_951_1_134 ec59007_951_1_1181 (ec59007_951_1_949 p) (ec59007_951_1_1775 p)) (ec59007_951_1_1771 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p)) (ec59007_951_1_3063 p)))

private theorem ec59007_951_1_3335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_1181 ec59007_951_1_1666 → @Eq Real ec59007_951_1_1181 ec59007_951_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1810 ec59007_951_1_1666) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p ec59007_951_1_90 ec59007_951_1_1181 ec59007_951_1_1810 ec59007_951_1_1666 (ec59007_951_1_3321 p)

private theorem ec59007_951_1_3339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_1352 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1057) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1057 (ec59007_951_1_1352 p) (ec59007_951_1_2814 p) (ec59007_951_1_3318 p)

private theorem ec59007_951_1_3340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1352 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1057) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1057 (ec59007_951_1_1352 p) (ec59007_951_1_2814 p) (ec59007_951_1_3318 p)

private theorem ec59007_951_1_3341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1057 (ec59007_951_1_2814 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1057 (ec59007_951_1_1352 p) (ec59007_951_1_2814 p) (ec59007_951_1_3318 p)

private theorem ec59007_951_1_3342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1063 (ec59007_951_1_2823 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1063 (ec59007_951_1_243 p) (ec59007_951_1_2823 p) (ec59007_951_1_3320 p)

private theorem ec59007_951_1_3343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1063) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1063 (ec59007_951_1_243 p) (ec59007_951_1_2823 p) (ec59007_951_1_3320 p)

private theorem ec59007_951_1_3344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1063) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1063 (ec59007_951_1_243 p) (ec59007_951_1_2823 p) (ec59007_951_1_3320 p)

private theorem ec59007_951_1_3351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_290 (ec59007_951_1_381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_463 (ec59007_951_1_1669 p) (Nat.add ec59007_951_1_1038 ec59007_951_1_1054) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_606 (Nat.mul (nat_lit 256) ec59007_951_1_515) (ec59007_951_1_1789 p ec59007_951_1_168 ec59007_951_1_405 (nat_lit 5865) (ec59007_951_1_1771 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec59007_951_1_2687 p))) (ec59007_951_1_1790 p (ec59007_951_1_243 p) ec59007_951_1_515 (nat_lit 256) (ec59007_951_1_1783 p ec59007_951_1_11 (ec59007_951_1_243 p) ec59007_951_1_538 (ec59007_951_1_2550 p))) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3334 p)

private theorem ec59007_951_1_3362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_102 p) ec59007_951_1_1936 → @Eq Real (ec59007_951_1_102 p) (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1768 ec59007_951_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p (ec59007_951_1_243 p) (ec59007_951_1_102 p) ec59007_951_1_1768 ec59007_951_1_1936 (ec59007_951_1_3343 p)

private theorem ec59007_951_1_3366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1312 (ec59007_951_1_3098 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1312 (ec59007_951_1_1159 p) (ec59007_951_1_3098 p) (ec59007_951_1_3301 p)

private theorem ec59007_951_1_3368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_1026) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_1026 (ec59007_951_1_242 p) (ec59007_951_1_2796 p) (ec59007_951_1_3341 p)

private theorem ec59007_951_1_3369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_1026 (ec59007_951_1_2796 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_1026 (ec59007_951_1_242 p) (ec59007_951_1_2796 p) (ec59007_951_1_3341 p)

private theorem ec59007_951_1_3370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_1026) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_1026 (ec59007_951_1_242 p) (ec59007_951_1_2796 p) (ec59007_951_1_3341 p)

private theorem ec59007_951_1_3372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_616 ec59007_951_1_778) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec59007_951_1_1604 p) ec59007_951_1_290 (ec59007_951_1_381 p) ec59007_951_1_616 ec59007_951_1_778 (ec59007_951_1_1613 p ec59007_951_1_168 ec59007_951_1_451 (nat_lit 5865) (ec59007_951_1_1600 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1614 p (ec59007_951_1_243 p) ec59007_951_1_714 (nat_lit 256) (ec59007_951_1_1588 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_3351 p)

private theorem ec59007_951_1_3373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.mul (Nat.succ (nat_lit 299)) ec59007_951_1_1028) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1617 p ec59007_951_1_1028 Bool.true (nat_lit 299) (ec59007_951_1_3372 p)

private theorem ec59007_951_1_3375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_1033) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_1033 (ec59007_951_1_926 p) (ec59007_951_1_2793 p) (ec59007_951_1_3342 p)

private theorem ec59007_951_1_3376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_1033 (ec59007_951_1_2793 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_1033 (ec59007_951_1_926 p) (ec59007_951_1_2793 p) (ec59007_951_1_3342 p)

private theorem ec59007_951_1_3377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_926 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_1033) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_1033 (ec59007_951_1_926 p) (ec59007_951_1_2793 p) (ec59007_951_1_3342 p)

private theorem ec59007_951_1_3381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) ec59007_951_1_1079 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec59007_951_1_1604 p) ec59007_951_1_1082 ec59007_951_1_1079 Bool.true Bool.false (ec59007_951_1_3373 p)

private theorem ec59007_951_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1604 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3381 p (ec59007_951_1_1617 p ec59007_951_1_1043 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec59007_951_1_1604 p) (ec59007_951_1_455 p) (ec59007_951_1_971 p) ec59007_951_1_765 ec59007_951_1_529 (ec59007_951_1_1613 p (ec59007_951_1_243 p) ec59007_951_1_732 (nat_lit 300) (ec59007_951_1_1600 p ec59007_951_1_110 (ec59007_951_1_243 p) (ec59007_951_1_1216 p) (ec59007_951_1_1584 p))) (ec59007_951_1_1588 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p)) (ec59007_951_1_818 p)))

private theorem ec59007_951_1_3392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec59007_951_1_242 p))) (Nat.mul (nat_lit 6) ec59007_951_1_1758) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p (ec59007_951_1_242 p) ec59007_951_1_1758 (nat_lit 6) (ec59007_951_1_3370 p)

private theorem ec59007_951_1_3402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_1578 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_987) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_987 (ec59007_951_1_1578 p) (ec59007_951_1_2714 p) (ec59007_951_1_3369 p)

private theorem ec59007_951_1_3403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1578 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_987) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_987 (ec59007_951_1_1578 p) (ec59007_951_1_2714 p) (ec59007_951_1_3369 p)

private theorem ec59007_951_1_3404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_987 (ec59007_951_1_2714 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_987 (ec59007_951_1_1578 p) (ec59007_951_1_2714 p) (ec59007_951_1_3369 p)

private theorem ec59007_951_1_3406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_1133 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_986) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_986 (ec59007_951_1_1133 p) (ec59007_951_1_2731 p) (ec59007_951_1_3376 p)

private theorem ec59007_951_1_3407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1133 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_986) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_986 (ec59007_951_1_1133 p) (ec59007_951_1_2731 p) (ec59007_951_1_3376 p)

private theorem ec59007_951_1_3408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_986 (ec59007_951_1_2731 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_986 (ec59007_951_1_1133 p) (ec59007_951_1_2731 p) (ec59007_951_1_3376 p)

private theorem ec59007_951_1_3416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_332 (ec59007_951_1_1013 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec59007_951_1_226 (ec59007_951_1_1422 p) (Nat.add ec59007_951_1_1082 ec59007_951_1_1079) ec59007_951_1_332 (ec59007_951_1_1013 p) (Nat.mul (nat_lit 439875) ec59007_951_1_428) (Nat.mul (nat_lit 64) ec59007_951_1_498) (ec59007_951_1_1614 p ec59007_951_1_168 ec59007_951_1_428 (nat_lit 439875) (ec59007_951_1_1588 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec59007_951_1_2657 p))) (ec59007_951_1_1613 p (ec59007_951_1_971 p) ec59007_951_1_498 (nat_lit 64) (ec59007_951_1_1600 p ec59007_951_1_27 (ec59007_951_1_971 p) ec59007_951_1_579 (ec59007_951_1_2398 p))) (nat_lit 3) ((by decide +kernel)) (ec59007_951_1_3389 p)

private theorem ec59007_951_1_3418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_984 p) (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1904 ec59007_951_1_1841) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_922 p) (ec59007_951_1_984 p) ec59007_951_1_1904 ec59007_951_1_1841 (ec59007_951_1_2983 p ec59007_951_1_1230 (ec59007_951_1_922 p) (ec59007_951_1_2952 p) (ec59007_951_1_3192 p)) (ec59007_951_1_3261 p)

private theorem ec59007_951_1_3419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1904 ec59007_951_1_1841) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3418 p (ec59007_951_1_962 p)

private theorem ec59007_951_1_3428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_975 p) ec59007_951_1_1863 → @Eq Real (ec59007_951_1_975 p) (ec59007_951_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1773 ec59007_951_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_431 p) (ec59007_951_1_975 p) ec59007_951_1_1773 ec59007_951_1_1863 (ec59007_951_1_3392 p)

private theorem ec59007_951_1_3433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_938 (ec59007_951_1_2680 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_938 ec59007_951_1_90 (ec59007_951_1_2680 p) (ec59007_951_1_3404 p)

private theorem ec59007_951_1_3434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_90) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_938) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_938 ec59007_951_1_90 (ec59007_951_1_2680 p) (ec59007_951_1_3404 p)

private theorem ec59007_951_1_3435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_938) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_938 ec59007_951_1_90 (ec59007_951_1_2680 p) (ec59007_951_1_3404 p)

private theorem ec59007_951_1_3438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_926 p) ec59007_951_1_1754 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1133 p) (ec59007_951_1_926 p)) (Nat.add ec59007_951_1_1736 ec59007_951_1_1754) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3003 p (ec59007_951_1_1133 p) (ec59007_951_1_926 p) ec59007_951_1_1736 ec59007_951_1_1754 (ec59007_951_1_3406 p)

private theorem ec59007_951_1_3439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_694 p) ec59007_951_1_2006 → @Eq Real (ec59007_951_1_1133 p) (ec59007_951_1_694 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1718 ec59007_951_1_2006) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3007 p (ec59007_951_1_1133 p) (ec59007_951_1_694 p) ec59007_951_1_1718 ec59007_951_1_2006 (ec59007_951_1_3407 p)

private theorem ec59007_951_1_3445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_102 p) (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1768 ec59007_951_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3362 p (ec59007_951_1_2996 p ec59007_951_1_1309 (ec59007_951_1_102 p) (ec59007_951_1_2971 p) (ec59007_951_1_2994 p))

private theorem ec59007_951_1_3446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_937 (ec59007_951_1_2706 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_937 (ec59007_951_1_330 p) (ec59007_951_1_2706 p) (ec59007_951_1_3408 p)

private theorem ec59007_951_1_3447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_937) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_937 (ec59007_951_1_330 p) (ec59007_951_1_2706 p) (ec59007_951_1_3408 p)

private theorem ec59007_951_1_3448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_937) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_937 (ec59007_951_1_330 p) (ec59007_951_1_2706 p) (ec59007_951_1_3408 p)

private theorem ec59007_951_1_3449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1768 ec59007_951_1_1936) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3445 p (ec59007_951_1_816 p)

private theorem ec59007_951_1_3456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 100663295)) ec59007_951_1_2376) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2376 Bool.false (nat_lit 100663295) (ec59007_951_1_3419 p)

private theorem ec59007_951_1_3457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_716 ec59007_951_1_863) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1969 p ec59007_951_1_332 (ec59007_951_1_1013 p) ec59007_951_1_716 ec59007_951_1_863 (ec59007_951_1_1965 p ec59007_951_1_168 ec59007_951_1_567 (nat_lit 439875) (ec59007_951_1_1956 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec59007_951_1_2851 p))) (ec59007_951_1_1961 p (ec59007_951_1_971 p) ec59007_951_1_830 (nat_lit 64) (ec59007_951_1_1959 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p))) (ec59007_951_1_3416 p)

private theorem ec59007_951_1_3459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.mul (Nat.succ (nat_lit 9)) ec59007_951_1_1122) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1976 p ec59007_951_1_1122 Bool.true (nat_lit 9) (ec59007_951_1_3457 p)

private theorem ec59007_951_1_3460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_94 ec59007_951_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1905 ec59007_951_1_1872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3246 p (ec59007_951_1_3241 p)

private theorem ec59007_951_1_3461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1905 ec59007_951_1_1872) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3460 p ec59007_951_1_286

private theorem ec59007_951_1_3462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) ec59007_951_1_815 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1161 ec59007_951_1_815) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1966 p ec59007_951_1_1161 ec59007_951_1_815 Bool.true Bool.true (ec59007_951_1_3459 p)

private theorem ec59007_951_1_3470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1263 (ec59007_951_1_3066 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1263 (ec59007_951_1_2522 p) (ec59007_951_1_3066 p) (ec59007_951_1_3366 p)

private theorem ec59007_951_1_3476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_1181 ec59007_951_1_1563 → @Eq Real ec59007_951_1_1181 ec59007_951_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1702 ec59007_951_1_1563) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p ec59007_951_1_90 ec59007_951_1_1181 ec59007_951_1_1702 ec59007_951_1_1563 (ec59007_951_1_3434 p)

private theorem ec59007_951_1_3477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_243 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_919 (ec59007_951_1_243 p) (ec59007_951_1_2658 p) (ec59007_951_1_3433 p)

private theorem ec59007_951_1_3478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_919 (ec59007_951_1_2658 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_919 (ec59007_951_1_243 p) (ec59007_951_1_2658 p) (ec59007_951_1_3433 p)

private theorem ec59007_951_1_3479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_243 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_919) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_919 (ec59007_951_1_243 p) (ec59007_951_1_2658 p) (ec59007_951_1_3433 p)

private theorem ec59007_951_1_3480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_485 p) ec59007_951_1_1566 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_485 p)) (Nat.add ec59007_951_1_1692 ec59007_951_1_1566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3003 p (ec59007_951_1_330 p) (ec59007_951_1_485 p) ec59007_951_1_1692 ec59007_951_1_1566 (ec59007_951_1_3448 p)

private theorem ec59007_951_1_3481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 127999)) ec59007_951_1_2362) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2362 Bool.false (nat_lit 127999) (ec59007_951_1_3449 p)

private theorem ec59007_951_1_3482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1578 p)) ec59007_951_1_1823 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p))) (Nat.add ec59007_951_1_1699 ec59007_951_1_1823) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3005 p (ec59007_951_1_330 p) (ec59007_951_1_1578 p) ec59007_951_1_1699 ec59007_951_1_1823 (ec59007_951_1_3447 p)

private theorem ec59007_951_1_3483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_908 (ec59007_951_1_2599 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_908 (ec59007_951_1_1570 p) (ec59007_951_1_2599 p) (ec59007_951_1_3446 p)

private theorem ec59007_951_1_3484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_1570 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_908 (ec59007_951_1_1570 p) (ec59007_951_1_2599 p) (ec59007_951_1_3446 p)

private theorem ec59007_951_1_3485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1570 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_908) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_908 (ec59007_951_1_1570 p) (ec59007_951_1_2599 p) (ec59007_951_1_3446 p)

private theorem ec59007_951_1_3486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1161 ec59007_951_1_815) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3462 p (ec59007_951_1_1976 p ec59007_951_1_727 Bool.true (nat_lit 4370077) (ec59007_951_1_1969 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_560 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_1957 p)) (ec59007_951_1_2885 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

private theorem ec59007_951_1_3488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 127999)) ec59007_951_1_2387) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2387 Bool.false (nat_lit 127999) (ec59007_951_1_3461 p)

private theorem ec59007_951_1_3490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2688 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2388 ec59007_951_1_2688) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2388 ec59007_951_1_2688 Bool.false Bool.false (ec59007_951_1_3456 p)

private theorem ec59007_951_1_3497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_102 p) ec59007_951_1_1931 → @Eq Real (ec59007_951_1_102 p) (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1681 ec59007_951_1_1931) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_243 p) (ec59007_951_1_102 p) ec59007_951_1_1681 ec59007_951_1_1931 (ec59007_951_1_3477 p)

private theorem ec59007_951_1_3500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_866 (ec59007_951_1_2583 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_866 (ec59007_951_1_926 p) (ec59007_951_1_2583 p) (ec59007_951_1_3478 p)

private theorem ec59007_951_1_3501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_926 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_866 (ec59007_951_1_926 p) (ec59007_951_1_2583 p) (ec59007_951_1_3478 p)

private theorem ec59007_951_1_3502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_866) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_866 (ec59007_951_1_926 p) (ec59007_951_1_2583 p) (ec59007_951_1_3478 p)

private theorem ec59007_951_1_3505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2428 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2378 ec59007_951_1_2428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2378 ec59007_951_1_2428 Bool.false Bool.false (ec59007_951_1_3481 p)

private theorem ec59007_951_1_3506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_884 (ec59007_951_1_2444 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_884 ec59007_951_1_1181 (ec59007_951_1_2444 p) (ec59007_951_1_3483 p)

private theorem ec59007_951_1_3507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_884 ec59007_951_1_1181 (ec59007_951_1_2444 p) (ec59007_951_1_3483 p)

private theorem ec59007_951_1_3508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_1181) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_884) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_884 ec59007_951_1_1181 (ec59007_951_1_2444 p) (ec59007_951_1_3483 p)

private theorem ec59007_951_1_3509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_1487 p) ec59007_951_1_2259 → @Eq Real (ec59007_951_1_1570 p) (ec59007_951_1_1487 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1679 ec59007_951_1_2259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3007 p (ec59007_951_1_1570 p) (ec59007_951_1_1487 p) ec59007_951_1_1679 ec59007_951_1_2259 (ec59007_951_1_3485 p)

private theorem ec59007_951_1_3523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_927 p) (ec59007_951_1_926 p))) (Nat.add ec59007_951_1_1918 ec59007_951_1_1763) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3005 p (ec59007_951_1_927 p) (ec59007_951_1_926 p) ec59007_951_1_1918 ec59007_951_1_1763 (ec59007_951_1_2997 p ec59007_951_1_1265 (ec59007_951_1_927 p) (ec59007_951_1_2960 p) (ec59007_951_1_3183 p)) (ec59007_951_1_3377 p)

private theorem ec59007_951_1_3526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_849 (ec59007_951_1_2520 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_849 (ec59007_951_1_330 p) (ec59007_951_1_2520 p) (ec59007_951_1_3500 p)

private theorem ec59007_951_1_3527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_330 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_849) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_849 (ec59007_951_1_330 p) (ec59007_951_1_2520 p) (ec59007_951_1_3500 p)

private theorem ec59007_951_1_3528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_330 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_849) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_849 (ec59007_951_1_330 p) (ec59007_951_1_2520 p) (ec59007_951_1_3500 p)

private theorem ec59007_951_1_3534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_828 ec59007_951_1_97 (ec59007_951_1_2308 p) (ec59007_951_1_3506 p)

private theorem ec59007_951_1_3535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_828 (ec59007_951_1_2308 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_828 ec59007_951_1_97 (ec59007_951_1_2308 p) (ec59007_951_1_3506 p)

private theorem ec59007_951_1_3536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_828) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_828 ec59007_951_1_97 (ec59007_951_1_2308 p) (ec59007_951_1_3506 p)

private theorem ec59007_951_1_3537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_243 p) ec59007_951_1_1782 → @LE.le Real Real.instLE ec59007_951_1_1181 (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1665 ec59007_951_1_1782) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p ec59007_951_1_1181 (ec59007_951_1_243 p) ec59007_951_1_1665 ec59007_951_1_1782 (ec59007_951_1_3508 p)

private theorem ec59007_951_1_3541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_912 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1234) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1234 (ec59007_951_1_912 p) (ec59007_951_1_3055 p) (ec59007_951_1_3470 p)

private theorem ec59007_951_1_3542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1234 (ec59007_951_1_3055 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1234 (ec59007_951_1_912 p) (ec59007_951_1_3055 p) (ec59007_951_1_3470 p)

private theorem ec59007_951_1_3550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_281 p) ec59007_951_1_1497 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_281 p)) (Nat.add ec59007_951_1_1640 ec59007_951_1_1497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2986 p (ec59007_951_1_330 p) (ec59007_951_1_281 p) ec59007_951_1_1640 ec59007_951_1_1497 (ec59007_951_1_3527 p)

private theorem ec59007_951_1_3551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_1352 p) ec59007_951_1_1846 → @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2338 ec59007_951_1_1846) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p (ec59007_951_1_1302 p) (ec59007_951_1_1352 p) ec59007_951_1_2338 ec59007_951_1_1846 (ec59007_951_1_3523 p)

private theorem ec59007_951_1_3552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_775 (ec59007_951_1_2348 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_775 (ec59007_951_1_969 p) (ec59007_951_1_2348 p) (ec59007_951_1_3526 p)

private theorem ec59007_951_1_3553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_969 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_775 (ec59007_951_1_969 p) (ec59007_951_1_2348 p) (ec59007_951_1_3526 p)

private theorem ec59007_951_1_3554 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_969 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_775) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_775 (ec59007_951_1_969 p) (ec59007_951_1_2348 p) (ec59007_951_1_3526 p)

private theorem ec59007_951_1_3555 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1578 p)) ec59007_951_1_1728 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p))) (Nat.add ec59007_951_1_1645 ec59007_951_1_1728) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2992 p (ec59007_951_1_330 p) (ec59007_951_1_1578 p) ec59007_951_1_1645 ec59007_951_1_1728 (ec59007_951_1_3528 p)

private theorem ec59007_951_1_3556 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_97)) (Nat.mul (nat_lit 10) ec59007_951_1_1629) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_97 ec59007_951_1_1629 (nat_lit 10) (ec59007_951_1_3534 p)

private theorem ec59007_951_1_3557 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_808 (ec59007_951_1_2225 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_808 ec59007_951_1_95 (ec59007_951_1_2225 p) (ec59007_951_1_3535 p)

private theorem ec59007_951_1_3558 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_808 ec59007_951_1_95 (ec59007_951_1_2225 p) (ec59007_951_1_3535 p)

private theorem ec59007_951_1_3559 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_808) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_808 ec59007_951_1_95 (ec59007_951_1_2225 p) (ec59007_951_1_3535 p)

private theorem ec59007_951_1_3560 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_1957 p) (Nat.add ec59007_951_1_1412 ec59007_951_1_1414) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1966 p ec59007_951_1_1412 ec59007_951_1_1414 Bool.true Bool.true (ec59007_951_1_1966 p ec59007_951_1_852 ec59007_951_1_1132 Bool.false Bool.true (ec59007_951_1_1976 p ec59007_951_1_782 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec59007_951_1_1957 p) ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_655 (nat_lit 0) (ec59007_951_1_1956 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_1957 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec59007_951_1_310 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)))) (ec59007_951_1_1976 p ec59007_951_1_1100 Bool.true (nat_lit 4095) (ec59007_951_1_1969 p ec59007_951_1_936 ec59007_951_1_312 ec59007_951_1_840 ec59007_951_1_675 (ec59007_951_1_1965 p ec59007_951_1_910 ec59007_951_1_790 (nat_lit 10) (ec59007_951_1_1956 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p))) (ec59007_951_1_1961 p ec59007_951_1_168 ec59007_951_1_560 (nat_lit 7) (ec59007_951_1_2885 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec59007_951_1_159 ec59007_951_1_1174 (Nat.add ec59007_951_1_504 ec59007_951_1_415) ec59007_951_1_936 ec59007_951_1_312 (Nat.mul (nat_lit 10) ec59007_951_1_437) (Nat.mul (nat_lit 7) ec59007_951_1_272) (ec59007_951_1_1304 ec59007_951_1_910 ec59007_951_1_437 (nat_lit 10) (ec59007_951_1_1278 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271)) (ec59007_951_1_1298 ec59007_951_1_168 ec59007_951_1_272 (nat_lit 7) (ec59007_951_1_1288 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_951_1_2113)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec59007_951_1_1274 ec59007_951_1_950 ec59007_951_1_341 ec59007_951_1_504 ec59007_951_1_415 (ec59007_951_1_1298 ec59007_951_1_910 ec59007_951_1_367 (nat_lit 100) (ec59007_951_1_1288 ec59007_951_1_85 ec59007_951_1_910 ec59007_951_1_545 ec59007_951_1_1271)) (ec59007_951_1_1304 ec59007_951_1_168 ec59007_951_1_232 (nat_lit 70) (ec59007_951_1_1278 (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec59007_951_1_2113)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))))) (ec59007_951_1_3486 p)

private theorem ec59007_951_1_3564 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_102 p) (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1681 ec59007_951_1_1931) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3497 p (ec59007_951_1_3182 p)

private theorem ec59007_951_1_3565 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1681 ec59007_951_1_1931) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3564 p (ec59007_951_1_816 p)

private theorem ec59007_951_1_3573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_351 p) ec59007_951_1_1390 → @Eq Real (ec59007_951_1_351 p) (ec59007_951_1_969 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1590 ec59007_951_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_969 p) (ec59007_951_1_351 p) ec59007_951_1_1590 ec59007_951_1_1390 (ec59007_951_1_3554 p)

private theorem ec59007_951_1_3574 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_1181 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_692 ec59007_951_1_1181 (ec59007_951_1_2087 p) (ec59007_951_1_3552 p)

private theorem ec59007_951_1_3575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_1181) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_692) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_692 ec59007_951_1_1181 (ec59007_951_1_2087 p) (ec59007_951_1_3552 p)

private theorem ec59007_951_1_3576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_692 (ec59007_951_1_2087 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_692 ec59007_951_1_1181 (ec59007_951_1_2087 p) (ec59007_951_1_3552 p)

private theorem ec59007_951_1_3577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_95)) (Nat.mul (nat_lit 256) ec59007_951_1_1611) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_95 ec59007_951_1_1611 (nat_lit 256) (ec59007_951_1_3558 p)

private theorem ec59007_951_1_3578 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_94) ec59007_951_1_1857 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_173 ec59007_951_1_94)) (Nat.add ec59007_951_1_1656 ec59007_951_1_1857) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3005 p ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_1656 ec59007_951_1_1857 (ec59007_951_1_3556 p)

private theorem ec59007_951_1_3583 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2234 p) (Nat.add ec59007_951_1_764 ec59007_951_1_1320) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3259 p (ec59007_951_1_3323 p)

private theorem ec59007_951_1_3584 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_485 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_683 (ec59007_951_1_485 p) (ec59007_951_1_2083 p) (ec59007_951_1_3557 p)

private theorem ec59007_951_1_3585 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_683 (ec59007_951_1_2083 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_683 (ec59007_951_1_485 p) (ec59007_951_1_2083 p) (ec59007_951_1_3557 p)

private theorem ec59007_951_1_3586 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_485 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_683) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_683 (ec59007_951_1_485 p) (ec59007_951_1_2083 p) (ec59007_951_1_3557 p)

private theorem ec59007_951_1_3588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 3690987263)) ec59007_951_1_2313) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2313 Bool.false (nat_lit 3690987263) (ec59007_951_1_3565 p)

private theorem ec59007_951_1_3592 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_1114 (ec59007_951_1_971 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec59007_951_1_421 (ec59007_951_1_1860 p) (Nat.add ec59007_951_1_1412 ec59007_951_1_1414) ec59007_951_1_1114 (ec59007_951_1_971 p) (Nat.add ec59007_951_1_680 ec59007_951_1_832) (ec59007_951_1_478 ec59007_951_1_227) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec59007_951_1_1957 p) ec59007_951_1_310 ec59007_951_1_946 ec59007_951_1_680 ec59007_951_1_832 (ec59007_951_1_1959 p ec59007_951_1_83 ec59007_951_1_310 ec59007_951_1_533 (ec59007_951_1_2792 p)) (ec59007_951_1_1961 p ec59007_951_1_910 ec59007_951_1_791 (nat_lit 64) (ec59007_951_1_1959 p ec59007_951_1_140 ec59007_951_1_910 ec59007_951_1_974 (ec59007_951_1_2651 p)))) (ec59007_951_1_1956 p ec59007_951_1_227 (ec59007_951_1_971 p) ec59007_951_1_1395 (ec59007_951_1_1958 p)) (nat_lit 639) ((by decide +kernel)) (ec59007_951_1_3560 p)

private theorem ec59007_951_1_3593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1726 p) ec59007_951_1_1866 → @LT.lt Real Real.instLT (ec59007_951_1_912 p) (ec59007_951_1_1726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1947 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p (ec59007_951_1_912 p) (ec59007_951_1_1726 p) ec59007_951_1_1947 ec59007_951_1_1866 (ec59007_951_1_3541 p)

private theorem ec59007_951_1_3598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1570 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_435 (ec59007_951_1_2172 p) ec59007_951_1_1591 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1570 p) (nat_lit 0) ec59007_951_1_554 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec59007_951_1_2234 p)) (ec59007_951_1_2233 p ec59007_951_1_19 (ec59007_951_1_1570 p) (ec59007_951_1_1023 p) (ec59007_951_1_2790 p)) (nat_lit 0) ((by decide +kernel)) (ec59007_951_1_3583 p)

private theorem ec59007_951_1_3599 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_97) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_581) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_581 ec59007_951_1_97 (ec59007_951_1_1990 p) (ec59007_951_1_3576 p)

private theorem ec59007_951_1_3600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_581) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_581 ec59007_951_1_97 (ec59007_951_1_1990 p) (ec59007_951_1_3576 p)

private theorem ec59007_951_1_3601 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_581 (ec59007_951_1_1990 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_581 ec59007_951_1_97 (ec59007_951_1_1990 p) (ec59007_951_1_3576 p)

private theorem ec59007_951_1_3602 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1570 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_1570 p) (ec59007_951_1_3598 p)

private theorem ec59007_951_1_3606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_243 p) ec59007_951_1_1672 → @LE.le Real Real.instLE ec59007_951_1_1181 (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1555 ec59007_951_1_1672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2985 p ec59007_951_1_1181 (ec59007_951_1_243 p) ec59007_951_1_1555 ec59007_951_1_1672 (ec59007_951_1_3575 p)

private theorem ec59007_951_1_3608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) ec59007_951_1_910) ec59007_951_1_1468 → @LE.le Real Real.instLE ec59007_951_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) ec59007_951_1_910) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1637 ec59007_951_1_1468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p ec59007_951_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) ec59007_951_1_910) ec59007_951_1_1637 ec59007_951_1_1468 (ec59007_951_1_3577 p)

private theorem ec59007_951_1_3609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_87) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_546) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_546 ec59007_951_1_87 (ec59007_951_1_1981 p) (ec59007_951_1_3585 p)

private theorem ec59007_951_1_3610 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_546 (ec59007_951_1_1981 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_546 ec59007_951_1_87 (ec59007_951_1_1981 p) (ec59007_951_1_3585 p)

private theorem ec59007_951_1_3611 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_87 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_546) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_546 ec59007_951_1_87 (ec59007_951_1_1981 p) (ec59007_951_1_3585 p)

private theorem ec59007_951_1_3613 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec59007_951_1_1528 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec59007_951_1_288 p) (ec59007_951_1_1528 p) (OAI.NumberTheory.ABC.Scale.log_N_le_q842 (OAI.NumberTheory.ABC.Effective.Params.σ p)) (ec59007_951_1_2061 p) (ec59007_951_1_3602 p)

private theorem ec59007_951_1_3614 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_1570 p) ec59007_951_1_1674 → @LE.le Real Real.instLE (ec59007_951_1_485 p) (ec59007_951_1_1570 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1560 ec59007_951_1_1674) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p (ec59007_951_1_485 p) (ec59007_951_1_1570 p) ec59007_951_1_1560 ec59007_951_1_1674 (ec59007_951_1_3586 p)

private theorem ec59007_951_1_3616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_926 p) (ec59007_951_1_225 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1954 ec59007_951_1_1653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_225 p) (ec59007_951_1_926 p) ec59007_951_1_1954 ec59007_951_1_1653 (ec59007_951_1_3019 p (nat_lit 200) (ec59007_951_1_3181 p)) (ec59007_951_1_3502 p)

private theorem ec59007_951_1_3618 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1954 ec59007_951_1_1653) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3616 p (ec59007_951_1_758 p)

private theorem ec59007_951_1_3619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2092 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2326 ec59007_951_1_2092) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2326 ec59007_951_1_2092 Bool.false Bool.false (ec59007_951_1_3588 p)

private theorem ec59007_951_1_3624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1213 (ec59007_951_1_3048 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1213 (ec59007_951_1_1314 p) (ec59007_951_1_3048 p) (ec59007_951_1_3542 p)

private theorem ec59007_951_1_3629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec59007_951_1_97)) (Nat.mul (nat_lit 10) ec59007_951_1_1518) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p ec59007_951_1_97 ec59007_951_1_1518 (nat_lit 10) (ec59007_951_1_3599 p)

private theorem ec59007_951_1_3633 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_363 (ec59007_951_1_281 p) (ec59007_951_1_1836 p) (ec59007_951_1_3601 p)

private theorem ec59007_951_1_3634 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_281 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_363 (ec59007_951_1_281 p) (ec59007_951_1_1836 p) (ec59007_951_1_3601 p)

private theorem ec59007_951_1_3635 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_363 (ec59007_951_1_1836 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_363 (ec59007_951_1_281 p) (ec59007_951_1_1836 p) (ec59007_951_1_3601 p)

private theorem ec59007_951_1_3637 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec59007_951_1_87) (Nat.mul (nat_lit 1) ec59007_951_1_1525) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3001 p ec59007_951_1_87 ec59007_951_1_1525 (nat_lit 1) (ec59007_951_1_3611 p)

private theorem ec59007_951_1_3638 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec59007_951_1_87)) (Nat.mul (nat_lit 256) ec59007_951_1_1538) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_87 ec59007_951_1_1538 (nat_lit 256) (ec59007_951_1_3609 p)

private theorem ec59007_951_1_3640 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_944 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_386 (ec59007_951_1_944 p) (ec59007_951_1_1630 p) (ec59007_951_1_3610 p)

private theorem ec59007_951_1_3641 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_944 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_386) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_386 (ec59007_951_1_944 p) (ec59007_951_1_1630 p) (ec59007_951_1_3610 p)

private theorem ec59007_951_1_3642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_386 (ec59007_951_1_1630 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_386 (ec59007_951_1_944 p) (ec59007_951_1_1630 p) (ec59007_951_1_3610 p)

private theorem ec59007_951_1_3644 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_922 p) ec59007_951_1_283 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec59007_951_1_922 p) ec59007_951_1_283) (ec59007_951_1_971 p) ec59007_951_1_1114 (ec59007_951_1_143 (nat_lit 64) (ec59007_951_1_922 p) ec59007_951_1_168 (ec59007_951_1_3067 p)) (ec59007_951_1_3592 p)

private theorem ec59007_951_1_3645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec59007_951_1_922 p) ec59007_951_1_283 (ec59007_951_1_3644 p)

private theorem ec59007_951_1_3648 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_927 p) (ec59007_951_1_926 p))) (Nat.add ec59007_951_1_1915 ec59007_951_1_1662) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2992 p (ec59007_951_1_927 p) (ec59007_951_1_926 p) ec59007_951_1_1915 ec59007_951_1_1662 (ec59007_951_1_2983 p ec59007_951_1_1266 (ec59007_951_1_927 p) (ec59007_951_1_2958 p) (ec59007_951_1_3180 p)) (ec59007_951_1_3501 p)

private theorem ec59007_951_1_3656 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2311) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2311 Bool.false (nat_lit 16777215) (ec59007_951_1_3618 p)

private theorem ec59007_951_1_3666 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_281 p))) (Nat.mul (nat_lit 65536) ec59007_951_1_1491) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p (ec59007_951_1_281 p) ec59007_951_1_1491 (nat_lit 65536) (ec59007_951_1_3634 p)

private theorem ec59007_951_1_3667 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_254 (ec59007_951_1_1396 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_254 (ec59007_951_1_892 p) (ec59007_951_1_1396 p) (ec59007_951_1_3635 p)

private theorem ec59007_951_1_3668 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_892 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_254 (ec59007_951_1_892 p) (ec59007_951_1_1396 p) (ec59007_951_1_3635 p)

private theorem ec59007_951_1_3669 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_892 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_254) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_254 (ec59007_951_1_892 p) (ec59007_951_1_1396 p) (ec59007_951_1_3635 p)

private theorem ec59007_951_1_3670 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_94) ec59007_951_1_1812 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_173 ec59007_951_1_94)) (Nat.add ec59007_951_1_1569 ec59007_951_1_1812) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2992 p ec59007_951_1_173 ec59007_951_1_94 ec59007_951_1_1569 ec59007_951_1_1812 (ec59007_951_1_3629 p)

private theorem ec59007_951_1_3673 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_910) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_270) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_270 ec59007_951_1_910 (ec59007_951_1_1155 p) (ec59007_951_1_3642 p)

private theorem ec59007_951_1_3674 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_270) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_270 ec59007_951_1_910 (ec59007_951_1_1155 p) (ec59007_951_1_3642 p)

private theorem ec59007_951_1_3675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_270 (ec59007_951_1_1155 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_270 ec59007_951_1_910 (ec59007_951_1_1155 p) (ec59007_951_1_3642 p)

private theorem ec59007_951_1_3676 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_95 ec59007_951_1_1599 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_197 ec59007_951_1_95) (Nat.add ec59007_951_1_1574 ec59007_951_1_1599) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3003 p ec59007_951_1_197 ec59007_951_1_95 ec59007_951_1_1574 ec59007_951_1_1599 (ec59007_951_1_3637 p)

private theorem ec59007_951_1_3677 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec59007_951_1_910) ec59007_951_1_1481 → @LE.le Real Real.instLE ec59007_951_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec59007_951_1_910) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1568 ec59007_951_1_1481) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p ec59007_951_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec59007_951_1_910) ec59007_951_1_1568 ec59007_951_1_1481 (ec59007_951_1_3638 p)

private theorem ec59007_951_1_3678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_424 p (ec59007_951_1_485 p)) ec59007_951_1_2164 → @LE.le Real Real.instLE (ec59007_951_1_944 p) (ec59007_951_1_424 p (ec59007_951_1_485 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1496 ec59007_951_1_2164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p (ec59007_951_1_944 p) (ec59007_951_1_424 p (ec59007_951_1_485 p)) ec59007_951_1_1496 ec59007_951_1_2164 (ec59007_951_1_3640 p)

private theorem ec59007_951_1_3680 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_975 p) (ec59007_951_1_431 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1773 ec59007_951_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3428 p (ec59007_951_1_3232 p)

private theorem ec59007_951_1_3681 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1773 ec59007_951_1_1863) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3680 p (ec59007_951_1_817 p)

private theorem ec59007_951_1_3682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_1352 p) ec59007_951_1_1777 → @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2292 ec59007_951_1_1777) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_1302 p) (ec59007_951_1_1352 p) ec59007_951_1_2292 ec59007_951_1_1777 (ec59007_951_1_3648 p)

private theorem ec59007_951_1_3683 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_94 ec59007_951_1_181 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1854 ec59007_951_1_1799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3324 p (ec59007_951_1_3319 p)

private theorem ec59007_951_1_3684 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1854 ec59007_951_1_1799) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3683 p ec59007_951_1_286

private theorem ec59007_951_1_3687 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_984 p) (ec59007_951_1_242 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1844 ec59007_951_1_1746) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3283 p (ec59007_951_1_3368 p)

private theorem ec59007_951_1_3689 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1844 ec59007_951_1_1746) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3687 p (ec59007_951_1_1467 p)

private theorem ec59007_951_1_3691 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2676 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2334 ec59007_951_1_2676) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2334 ec59007_951_1_2676 Bool.false Bool.false (ec59007_951_1_3656 p)

private theorem ec59007_951_1_3692 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_154 (ec59007_951_1_973 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_154 ec59007_951_1_910 (ec59007_951_1_973 p) (ec59007_951_1_3667 p)

private theorem ec59007_951_1_3693 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_910 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_154 ec59007_951_1_910 (ec59007_951_1_973 p) (ec59007_951_1_3667 p)

private theorem ec59007_951_1_3694 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_910) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_154 ec59007_951_1_910 (ec59007_951_1_973 p) (ec59007_951_1_3667 p)

private theorem ec59007_951_1_3696 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_98 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_157 ec59007_951_1_98 (ec59007_951_1_966 p) (ec59007_951_1_3675 p)

private theorem ec59007_951_1_3697 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_98) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_157) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_157 ec59007_951_1_98 (ec59007_951_1_966 p) (ec59007_951_1_3675 p)

private theorem ec59007_951_1_3698 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_157 (ec59007_951_1_966 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_157 ec59007_951_1_98 (ec59007_951_1_966 p) (ec59007_951_1_3675 p)

private theorem ec59007_951_1_3699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_951_1_910)) (Nat.mul (nat_lit 594) ec59007_951_1_1450) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_910 ec59007_951_1_1450 (nat_lit 594) (ec59007_951_1_3673 p)

private theorem ec59007_951_1_3700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_951_1_910) (Nat.mul (nat_lit 100) ec59007_951_1_1440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3016 p (nat_lit 100) (ec59007_951_1_3674 p)

private theorem ec59007_951_1_3701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec59007_951_1_910) (Nat.mul (nat_lit 719) ec59007_951_1_1440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3016 p (nat_lit 719) (ec59007_951_1_3674 p)

private theorem ec59007_951_1_3702 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) ec59007_951_1_910) (Nat.mul (nat_lit 1833) ec59007_951_1_1440) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3016 p (nat_lit 1833) (ec59007_951_1_3674 p)

private theorem ec59007_951_1_3703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_424 p (ec59007_951_1_281 p)) ec59007_951_1_2110 → @Eq Real (ec59007_951_1_892 p) (ec59007_951_1_424 p (ec59007_951_1_281 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1449 ec59007_951_1_2110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec59007_951_1_2984 p) (ec59007_951_1_892 p) (ec59007_951_1_424 p (ec59007_951_1_281 p)) ec59007_951_1_1449 ec59007_951_1_2110 (ec59007_951_1_3669 p)

private theorem ec59007_951_1_3704 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_102 p) ec59007_951_1_284) ec59007_951_1_2243 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_281 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_102 p) ec59007_951_1_284) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1514 ec59007_951_1_2243) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2991 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_281 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_102 p) ec59007_951_1_284) ec59007_951_1_1514 ec59007_951_1_2243 (ec59007_951_1_3666 p)

private theorem ec59007_951_1_3707 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_97 ec59007_951_1_1627 → @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1450 ec59007_951_1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_1450 ec59007_951_1_1627 (ec59007_951_1_3673 p)

private theorem ec59007_951_1_3713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2315) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2315 Bool.false (nat_lit 16777215) (ec59007_951_1_3681 p)

private theorem ec59007_951_1_3717 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 3690987263)) ec59007_951_1_2314) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2314 Bool.false (nat_lit 3690987263) (ec59007_951_1_3684 p)

private theorem ec59007_951_1_3722 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 ec59007_951_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p ec59007_951_1_35 (ec59007_951_1_351 p) ec59007_951_1_582 (ec59007_951_1_3692 p)

private theorem ec59007_951_1_3723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 ec59007_951_1_35) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p ec59007_951_1_35 (ec59007_951_1_351 p) ec59007_951_1_582 (ec59007_951_1_3692 p)

private theorem ec59007_951_1_3724 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) ec59007_951_1_35 ec59007_951_1_582 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2980 p ec59007_951_1_35 (ec59007_951_1_351 p) ec59007_951_1_582 (ec59007_951_1_3692 p)

private theorem ec59007_951_1_3725 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_854 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1408 ec59007_951_1_1172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3136 p ec59007_951_1_1172 (ec59007_951_1_854 p) (ec59007_951_1_3044 p) (ec59007_951_1_3624 p)

private theorem ec59007_951_1_3726 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1172 (ec59007_951_1_3044 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1172 (ec59007_951_1_854 p) (ec59007_951_1_3044 p) (ec59007_951_1_3624 p)

private theorem ec59007_951_1_3729 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 100663295)) ec59007_951_1_2290) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2290 Bool.false (nat_lit 100663295) (ec59007_951_1_3689 p)

private theorem ec59007_951_1_3730 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec59007_951_1_910)) (Nat.mul (nat_lit 594) ec59007_951_1_1416) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2989 p ec59007_951_1_910 ec59007_951_1_1416 (nat_lit 594) (ec59007_951_1_3694 p)

private theorem ec59007_951_1_3731 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec59007_951_1_910) (Nat.mul (nat_lit 100) ec59007_951_1_1411) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2987 p ec59007_951_1_910 ec59007_951_1_1411 (nat_lit 100) (ec59007_951_1_3693 p)

private theorem ec59007_951_1_3732 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_97 ec59007_951_1_1531 → @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1416 ec59007_951_1_1531) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p ec59007_951_1_910 ec59007_951_1_97 ec59007_951_1_1416 ec59007_951_1_1531 (ec59007_951_1_3694 p)

private theorem ec59007_951_1_3733 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 ec59007_951_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p ec59007_951_1_63 ec59007_951_1_168 (ec59007_951_1_671 p) (ec59007_951_1_3698 p)

private theorem ec59007_951_1_3734 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) ec59007_951_1_63 (ec59007_951_1_671 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2995 p ec59007_951_1_63 ec59007_951_1_168 (ec59007_951_1_671 p) (ec59007_951_1_3698 p)

private theorem ec59007_951_1_3735 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 ec59007_951_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p ec59007_951_1_63 ec59007_951_1_168 (ec59007_951_1_671 p) (ec59007_951_1_3698 p)

private theorem ec59007_951_1_3736 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_598 ec59007_951_1_2118 → @Eq Real ec59007_951_1_98 ec59007_951_1_598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1407 ec59007_951_1_2118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3007 p ec59007_951_1_98 ec59007_951_1_598 ec59007_951_1_1407 ec59007_951_1_2118 (ec59007_951_1_3697 p)

private theorem ec59007_951_1_3737 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_204 ec59007_951_1_1908 → @LE.le Real Real.instLE ec59007_951_1_931 ec59007_951_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1482 ec59007_951_1_1908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3008 p ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_1482 ec59007_951_1_1908 (ec59007_951_1_3699 p)

private theorem ec59007_951_1_3745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec59007_951_1_168) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1317 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2983 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7427640235712282848893255564)) (ec59007_951_1_3724 p)

private theorem ec59007_951_1_3746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) ec59007_951_1_168 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1317 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2981 p (nat_lit 1) ec59007_951_1_168 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7427640235712282848893255564)) (ec59007_951_1_3724 p)

private theorem ec59007_951_1_3748 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2653 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2327 ec59007_951_1_2653) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2327 ec59007_951_1_2653 Bool.false Bool.false (ec59007_951_1_3717 p)

private theorem ec59007_951_1_3749 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_351 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec59007_951_1_1334 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2997 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41712312)) (ec59007_951_1_3734 p)

private theorem ec59007_951_1_3750 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (ec59007_951_1_351 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1334 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2996 p (nat_lit 1) (ec59007_951_1_351 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41712312)) (ec59007_951_1_3734 p)

private theorem ec59007_951_1_3751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1352 p)) ec59007_951_1_1774 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p))) (Nat.add ec59007_951_1_1380 ec59007_951_1_1774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2992 p (ec59007_951_1_351 p) (ec59007_951_1_1352 p) ec59007_951_1_1380 ec59007_951_1_1774 (ec59007_951_1_3722 p)

private theorem ec59007_951_1_3752 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_951_1_168)) (Nat.mul (nat_lit 69) ec59007_951_1_1388) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2999 p ec59007_951_1_168 ec59007_951_1_1388 (nat_lit 69) (ec59007_951_1_3735 p)

private theorem ec59007_951_1_3753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_204 ec59007_951_1_1843 → @LE.le Real Real.instLE ec59007_951_1_931 ec59007_951_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1438 ec59007_951_1_1843) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2985 p ec59007_951_1_931 ec59007_951_1_204 ec59007_951_1_1438 ec59007_951_1_1843 (ec59007_951_1_3730 p)

private theorem ec59007_951_1_3755 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1755 p)) (ec59007_951_1_1343 ec59007_951_1_1233) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 41712312) ec59007_951_1_1334 (Nat.add (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1343 ec59007_951_1_1233) (ec59007_951_1_1345 ec59007_951_1_386))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_944 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (ec59007_951_1_944 p) (ec59007_951_1_1755 p) (ec59007_951_1_1345 ec59007_951_1_386) (ec59007_951_1_1343 ec59007_951_1_1233) (ec59007_951_1_3641 p)

private theorem ec59007_951_1_3756 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2303 ec59007_951_1_2811) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2303 ec59007_951_1_2811 Bool.false Bool.false (ec59007_951_1_3729 p)

private theorem ec59007_951_1_3764 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec59007_951_1_168)) (Nat.mul (nat_lit 18446744073709551616) ec59007_951_1_1363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3011 p (nat_lit 18446744073709551616) (ec59007_951_1_3745 p)

private theorem ec59007_951_1_3765 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec59007_951_1_168)) (Nat.mul (nat_lit 69) ec59007_951_1_1363) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3011 p (nat_lit 69) (ec59007_951_1_3745 p)

private theorem ec59007_951_1_3766 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec59007_951_1_168) (Nat.mul (nat_lit 1048576) ec59007_951_1_1353) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2987 p ec59007_951_1_168 ec59007_951_1_1353 (nat_lit 1048576) (ec59007_951_1_3746 p)

private theorem ec59007_951_1_3771 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add (nat_lit 0) ec59007_951_1_1378) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3002 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_1378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2998 p)) (ec59007_951_1_3733 p)

private theorem ec59007_951_1_3772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add (nat_lit 0) ec59007_951_1_1378) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3771 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_951_1_3774 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_98 ec59007_951_1_1419 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) ec59007_951_1_98) (Nat.add ec59007_951_1_1355 ec59007_951_1_1419) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3003 p (ec59007_951_1_351 p) ec59007_951_1_98 ec59007_951_1_1355 ec59007_951_1_1419 (ec59007_951_1_3750 p)

private theorem ec59007_951_1_3775 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_3137 p) (ec59007_951_1_1726 p) ec59007_951_1_1866 → @LT.lt Real Real.instLT (ec59007_951_1_854 p) (ec59007_951_1_1726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1912 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3141 p (ec59007_951_1_854 p) (ec59007_951_1_1726 p) ec59007_951_1_1912 ec59007_951_1_1866 (ec59007_951_1_3725 p)

private theorem ec59007_951_1_3776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_950 ec59007_951_1_1474 → @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1410 ec59007_951_1_1474) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3002 p ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_1410 ec59007_951_1_1474 (ec59007_951_1_3752 p)

private theorem ec59007_951_1_3777 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1352 p)) ec59007_951_1_1855 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p))) (Nat.add ec59007_951_1_1362 ec59007_951_1_1855) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3005 p (ec59007_951_1_351 p) (ec59007_951_1_1352 p) ec59007_951_1_1362 ec59007_951_1_1855 (ec59007_951_1_3749 p)

private theorem ec59007_951_1_3781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec59007_951_1_1755 p)) (ec59007_951_1_1340 ec59007_951_1_1212) → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (Nat.add (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1340 ec59007_951_1_1212) (ec59007_951_1_1341 ec59007_951_1_254))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_892 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (ec59007_951_1_892 p) (ec59007_951_1_1755 p) (ec59007_951_1_1341 ec59007_951_1_254) (ec59007_951_1_1340 ec59007_951_1_1212) (ec59007_951_1_3668 p)

private theorem ec59007_951_1_3786 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add (nat_lit 0) ec59007_951_1_1353) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2991 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec59007_951_1_168 (nat_lit 0) ec59007_951_1_1353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec59007_951_1_2984 p)) (ec59007_951_1_3746 p)

private theorem ec59007_951_1_3787 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add (nat_lit 0) ec59007_951_1_1353) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3786 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec59007_951_1_3790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_950 ec59007_951_1_1455 → @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1385 ec59007_951_1_1455) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2991 p ec59007_951_1_327 ec59007_951_1_950 ec59007_951_1_1385 ec59007_951_1_1455 (ec59007_951_1_3765 p)

private theorem ec59007_951_1_3791 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_922 p) ec59007_951_1_1909 → @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1376 ec59007_951_1_1909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2991 p ec59007_951_1_283 (ec59007_951_1_922 p) ec59007_951_1_1376 ec59007_951_1_1909 (ec59007_951_1_3764 p)

private theorem ec59007_951_1_3792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 2888477)) ec59007_951_1_1420) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_1420 Bool.true (nat_lit 2888477) (ec59007_951_1_3772 p)

private theorem ec59007_951_1_3793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1140 (ec59007_951_1_3037 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1140 (ec59007_951_1_1547 p) (ec59007_951_1_3037 p) (ec59007_951_1_3726 p)

private theorem ec59007_951_1_3796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p))) (Nat.add ec59007_951_1_1699 ec59007_951_1_1823) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3482 p (ec59007_951_1_3289 p)

private theorem ec59007_951_1_3805 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 1856910058928070496641345814)) ec59007_951_1_1379) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_1379 Bool.true (nat_lit 1856910058928070496641345814) (ec59007_951_1_3787 p)

private theorem ec59007_951_1_3812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_1755 p) ec59007_951_1_1910 → @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2272 ec59007_951_1_1910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p (ec59007_951_1_1697 p) (ec59007_951_1_1755 p) ec59007_951_1_2272 ec59007_951_1_1910 (ec59007_951_1_3796 p)

private theorem ec59007_951_1_3813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_969 p) (ec59007_951_1_975 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1867 ec59007_951_1_1580) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3254 p (ec59007_951_1_3553 p)

private theorem ec59007_951_1_3815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1867 ec59007_951_1_1580) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3813 p (ec59007_951_1_1430 p)

private theorem ec59007_951_1_3816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_173 ec59007_951_1_94)) (Nat.add ec59007_951_1_1656 ec59007_951_1_1857) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3578 p (ec59007_951_1_3242 p)

private theorem ec59007_951_1_3821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2338 ec59007_951_1_1846) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3551 p (ec59007_951_1_3265 p)

private theorem ec59007_951_1_3832 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2261) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2261 Bool.false (nat_lit 16777215) (ec59007_951_1_3815 p)

private theorem ec59007_951_1_3833 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_102 p) ec59007_951_1_284) (Nat.add ec59007_951_1_1931 ec59007_951_1_1382) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2986 p (ec59007_951_1_102 p) ec59007_951_1_284 ec59007_951_1_1931 ec59007_951_1_1382 (ec59007_951_1_3182 p) (ec59007_951_1_3766 p)

private theorem ec59007_951_1_3834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) ec59007_951_1_90 ec59007_951_1_1796 → @Eq Real ec59007_951_1_90 ec59007_951_1_573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2271 ec59007_951_1_1796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_2271 ec59007_951_1_1796 (ec59007_951_1_3816 p)

private theorem ec59007_951_1_3839 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_1133 p) (ec59007_951_1_926 p)) (Nat.add ec59007_951_1_1736 ec59007_951_1_1754) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3438 p (ec59007_951_1_3375 p)

private theorem ec59007_951_1_3842 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p) ec59007_951_1_1130 (ec59007_951_1_3029 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3135 p ec59007_951_1_1130 (ec59007_951_1_882 p) (ec59007_951_1_3029 p) (ec59007_951_1_3793 p)

private theorem ec59007_951_1_3850 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2330 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2267 ec59007_951_1_2330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2267 ec59007_951_1_2330 Bool.false Bool.false (ec59007_951_1_3832 p)

private theorem ec59007_951_1_3851 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_1181 ec59007_951_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1810 ec59007_951_1_1666) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3335 p (ec59007_951_1_3507 p)

private theorem ec59007_951_1_3852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1810 ec59007_951_1_1666) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3851 p ec59007_951_1_1687

private theorem ec59007_951_1_3855 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 41712312) ec59007_951_1_1334 (Nat.add (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1343 ec59007_951_1_1233) (ec59007_951_1_1345 ec59007_951_1_386))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_944 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3755 p (ec59007_951_1_2997 p ec59007_951_1_1233 (ec59007_951_1_1755 p) (ec59007_951_1_2928 p) (ec59007_951_1_3193 p))

private theorem ec59007_951_1_3856 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 41712312) ec59007_951_1_1334 (Nat.add (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (Nat.mul (Nat.succ (nat_lit 6399)) (Nat.add (ec59007_951_1_1343 ec59007_951_1_1233) (ec59007_951_1_1345 ec59007_951_1_386))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_944 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3855 p (nat_lit 6399)

private theorem ec59007_951_1_3857 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 41712312) ec59007_951_1_1334 (ec59007_951_1_2976 p)) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_944 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3856 p ((by decide +kernel))

private theorem ec59007_951_1_3866 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2338 ec59007_951_1_1846) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3821 p (ec59007_951_1_3185 p)

private theorem ec59007_951_1_3870 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 127999)) ec59007_951_1_2254) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2254 Bool.false (nat_lit 127999) (ec59007_951_1_3852 p)

private theorem ec59007_951_1_3877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_1181 (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1665 ec59007_951_1_1782) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3537 p (ec59007_951_1_3344 p)

private theorem ec59007_951_1_3890 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2611) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2611 Bool.false (nat_lit 6399) (ec59007_951_1_3866 p)

private theorem ec59007_951_1_3893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 725355491768777505309097984) ec59007_951_1_1408 (ec59007_951_1_3118 p)) (ec59007_951_1_1726 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec59007_951_1_1408 ec59007_951_1_1102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3139 p ec59007_951_1_1102 (ec59007_951_1_1726 p) (ec59007_951_1_3013 p) (ec59007_951_1_3842 p)

private theorem ec59007_951_1_3897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_283 (ec59007_951_1_922 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1376 ec59007_951_1_1909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3791 p (ec59007_951_1_2981 p ec59007_951_1_1230 (ec59007_951_1_922 p) (ec59007_951_1_2952 p) (ec59007_951_1_3192 p))

private theorem ec59007_951_1_3898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_931 ec59007_951_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1482 ec59007_951_1_1908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3737 p (ec59007_951_1_3214 p)

private theorem ec59007_951_1_3899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1482 ec59007_951_1_1908) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3898 p ec59007_951_1_649

private theorem ec59007_951_1_3908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1665 ec59007_951_1_1782) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3877 p (ec59007_951_1_3063 p)

private theorem ec59007_951_1_3916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (Nat.add (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (Nat.mul (Nat.succ n) (Nat.add (ec59007_951_1_1340 ec59007_951_1_1212) (ec59007_951_1_1341 ec59007_951_1_254))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_892 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3781 p (ec59007_951_1_2983 p ec59007_951_1_1212 (ec59007_951_1_1755 p) (ec59007_951_1_2915 p) (ec59007_951_1_3201 p))

private theorem ec59007_951_1_3917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (Nat.add (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (Nat.mul (Nat.succ (nat_lit 16777215)) (Nat.add (ec59007_951_1_1340 ec59007_951_1_1212) (ec59007_951_1_1341 ec59007_951_1_254))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_892 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3916 p (nat_lit 16777215)

private theorem ec59007_951_1_3918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7427640235712282848893255564) ec59007_951_1_1317 (ec59007_951_1_2975 p)) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) Bool.true → @LT.lt Real Real.instLT (ec59007_951_1_892 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3917 p ((by decide +kernel))

private theorem ec59007_951_1_3923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 4999)) ec59007_951_1_2251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2251 Bool.false (nat_lit 4999) (ec59007_951_1_3899 p)

private theorem ec59007_951_1_3925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2415 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2622 ec59007_951_1_2415) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2622 ec59007_951_1_2415 Bool.false Bool.false (ec59007_951_1_3890 p)

private theorem ec59007_951_1_3927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 127999)) ec59007_951_1_2245) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2245 Bool.false (nat_lit 127999) (ec59007_951_1_3908 p)

private theorem ec59007_951_1_3928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2272 ec59007_951_1_1910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3812 p (ec59007_951_1_2996 p ec59007_951_1_1233 (ec59007_951_1_1755 p) (ec59007_951_1_2928 p) (ec59007_951_1_3193 p))

private theorem ec59007_951_1_3931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_1459 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2265 ec59007_951_1_1459) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2265 ec59007_951_1_1459 Bool.false Bool.true (ec59007_951_1_3923 p)

private theorem ec59007_951_1_3934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_1578 p))) (Nat.add ec59007_951_1_1645 ec59007_951_1_1728) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3555 p (ec59007_951_1_3403 p)

private theorem ec59007_951_1_3935 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_173 ec59007_951_1_94)) (Nat.add ec59007_951_1_1569 ec59007_951_1_1812) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3670 p (ec59007_951_1_3317 p)

private theorem ec59007_951_1_3947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2800 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2258 ec59007_951_1_2800) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2258 ec59007_951_1_2800 Bool.false Bool.false (ec59007_951_1_3927 p)

private theorem ec59007_951_1_3957 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_1755 p) ec59007_951_1_1885 → @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2215 ec59007_951_1_1885) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_1697 p) (ec59007_951_1_1755 p) ec59007_951_1_2215 ec59007_951_1_1885 (ec59007_951_1_3934 p)

private theorem ec59007_951_1_3958 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) ec59007_951_1_90 ec59007_951_1_1703 → @Eq Real ec59007_951_1_90 ec59007_951_1_573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2224 ec59007_951_1_1703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p ec59007_951_1_573 ec59007_951_1_90 ec59007_951_1_2224 ec59007_951_1_1703 (ec59007_951_1_3935 p)

private theorem ec59007_951_1_3960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p))) (Nat.add ec59007_951_1_1362 ec59007_951_1_1855) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3777 p (ec59007_951_1_3264 p)

private theorem ec59007_951_1_3963 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1352 p) (ec59007_951_1_1302 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2292 ec59007_951_1_1777) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3682 p (ec59007_951_1_3339 p)

private theorem ec59007_951_1_3971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2272 ec59007_951_1_1910) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3928 p (ec59007_951_1_3190 p)

private theorem ec59007_951_1_3974 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (ec59007_951_1_1578 p) ec59007_951_1_1828 → @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2166 ec59007_951_1_1828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3006 p (ec59007_951_1_1503 p) (ec59007_951_1_1578 p) ec59007_951_1_2166 ec59007_951_1_1828 (ec59007_951_1_3960 p)

private theorem ec59007_951_1_3978 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_931 ec59007_951_1_204 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1438 ec59007_951_1_1843) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3753 p (ec59007_951_1_3307 p)

private theorem ec59007_951_1_3979 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1438 ec59007_951_1_1843) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3978 p ec59007_951_1_649

private theorem ec59007_951_1_3992 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_1181 ec59007_951_1_90 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1702 ec59007_951_1_1563) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3476 p (ec59007_951_1_3574 p)

private theorem ec59007_951_1_3993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1702 ec59007_951_1_1563) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3992 p ec59007_951_1_1687

private theorem ec59007_951_1_3994 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2596) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2596 Bool.false (nat_lit 6399) (ec59007_951_1_3971 p)

private theorem ec59007_951_1_3996 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_485 p)) (Nat.add ec59007_951_1_1692 ec59007_951_1_1566) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3480 p (ec59007_951_1_3584 p)

private theorem ec59007_951_1_3998 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 144179189)) ec59007_951_1_2216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2216 Bool.false (nat_lit 144179189) (ec59007_951_1_3979 p)

private theorem ec59007_951_1_4007 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 3690987263)) ec59007_951_1_2167) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2167 Bool.false (nat_lit 3690987263) (ec59007_951_1_3993 p)

private theorem ec59007_951_1_4008 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) (ec59007_951_1_1352 p))) (Nat.add ec59007_951_1_1380 ec59007_951_1_1774) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3751 p (ec59007_951_1_3340 p)

private theorem ec59007_951_1_4009 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_1181 (ec59007_951_1_243 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1555 ec59007_951_1_1672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3606 p (ec59007_951_1_3479 p)

private theorem ec59007_951_1_4011 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_485 p) (ec59007_951_1_1570 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1560 ec59007_951_1_1674) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3614 p (ec59007_951_1_3484 p)

private theorem ec59007_951_1_4012 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2708 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2601 ec59007_951_1_2708) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2601 ec59007_951_1_2708 Bool.false Bool.false (ec59007_951_1_3994 p)

private theorem ec59007_951_1_4013 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2292 ec59007_951_1_1777) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3963 p (ec59007_951_1_3185 p)

private theorem ec59007_951_1_4014 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2227 ec59007_951_1_2170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2227 ec59007_951_1_2170 Bool.false Bool.false (ec59007_951_1_3998 p)

private theorem ec59007_951_1_4025 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2542 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2196 ec59007_951_1_2542) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2196 ec59007_951_1_2542 Bool.false Bool.false (ec59007_951_1_4007 p)

private theorem ec59007_951_1_4026 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (ec59007_951_1_1578 p) ec59007_951_1_1722 → @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2144 ec59007_951_1_1722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2990 p (ec59007_951_1_1503 p) (ec59007_951_1_1578 p) ec59007_951_1_2144 ec59007_951_1_1722 (ec59007_951_1_4008 p)

private theorem ec59007_951_1_4032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1555 ec59007_951_1_1672) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4009 p (ec59007_951_1_3063 p)

private theorem ec59007_951_1_4036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2585) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2585 Bool.false (nat_lit 16777215) (ec59007_951_1_4013 p)

private theorem ec59007_951_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 3690987263)) ec59007_951_1_2154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2154 Bool.false (nat_lit 3690987263) (ec59007_951_1_4032 p)

private theorem ec59007_951_1_4044 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2513 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2591 ec59007_951_1_2513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2591 ec59007_951_1_2513 Bool.false Bool.false (ec59007_951_1_4036 p)

private theorem ec59007_951_1_4060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_90 ec59007_951_1_573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2271 ec59007_951_1_1796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3834 p (ec59007_951_1_3322 p)

private theorem ec59007_951_1_4061 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2271 ec59007_951_1_1796) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4060 p ec59007_951_1_647

private theorem ec59007_951_1_4072 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2984 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_330 p) (ec59007_951_1_281 p)) (Nat.add ec59007_951_1_1640 ec59007_951_1_1497) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3550 p (ec59007_951_1_3633 p)

private theorem ec59007_951_1_4074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 127999)) ec59007_951_1_2567) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2567 Bool.false (nat_lit 127999) (ec59007_951_1_4061 p)

private theorem ec59007_951_1_4075 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1755 p) (ec59007_951_1_1697 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2215 ec59007_951_1_1885) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3957 p (ec59007_951_1_2981 p ec59007_951_1_1212 (ec59007_951_1_1755 p) (ec59007_951_1_2915 p) (ec59007_951_1_3201 p))

private theorem ec59007_951_1_4085 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1450 ec59007_951_1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3707 p (ec59007_951_1_3536 p)

private theorem ec59007_951_1_4086 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1450 ec59007_951_1_1627) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4085 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_951_1_4090 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec59007_951_1_197 ec59007_951_1_95) (Nat.add ec59007_951_1_1574 ec59007_951_1_1599) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3676 p (ec59007_951_1_3559 p)

private theorem ec59007_951_1_4096 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2401 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2576 ec59007_951_1_2401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2576 ec59007_951_1_2401 Bool.false Bool.false (ec59007_951_1_4074 p)

private theorem ec59007_951_1_4110 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 1279999)) ec59007_951_1_2098) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2098 Bool.false (nat_lit 1279999) (ec59007_951_1_4086 p)

private theorem ec59007_951_1_4124 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2263 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2117 ec59007_951_1_2263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2117 ec59007_951_1_2263 Bool.false Bool.false (ec59007_951_1_4110 p)

private theorem ec59007_951_1_4125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2215 ec59007_951_1_1885) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4075 p (ec59007_951_1_3190 p)

private theorem ec59007_951_1_4134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_351 p) (ec59007_951_1_969 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1590 ec59007_951_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3573 p (ec59007_951_1_3723 p)

private theorem ec59007_951_1_4136 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1590 ec59007_951_1_1390) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4134 p (ec59007_951_1_1544 p)

private theorem ec59007_951_1_4138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1833) ec59007_951_1_910) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1637 ec59007_951_1_1468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3608 p (ec59007_951_1_3702 p)

private theorem ec59007_951_1_4139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1637 ec59007_951_1_1468) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4138 p ec59007_951_1_642.2

private theorem ec59007_951_1_4143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2559) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2559 Bool.false (nat_lit 16777215) (ec59007_951_1_4125 p)

private theorem ec59007_951_1_4144 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2079) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2079 Bool.false (nat_lit 16777215) (ec59007_951_1_4136 p)

private theorem ec59007_951_1_4145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_97 ec59007_951_1_910 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1416 ec59007_951_1_1531) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3732 p (ec59007_951_1_3600 p)

private theorem ec59007_951_1_4146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1416 ec59007_951_1_1531) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4145 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec59007_951_1_4148 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec59007_951_1_2109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2109 Bool.false (nat_lit 24) (ec59007_951_1_4139 p)

private theorem ec59007_951_1_4159 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2238 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2562 ec59007_951_1_2238) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2562 ec59007_951_1_2238 Bool.false Bool.true (ec59007_951_1_4143 p)

private theorem ec59007_951_1_4163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 36909872639)) ec59007_951_1_2066) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2066 Bool.false (nat_lit 36909872639) (ec59007_951_1_4146 p)

private theorem ec59007_951_1_4164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2166 ec59007_951_1_1828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3974 p (ec59007_951_1_3290 p)

private theorem ec59007_951_1_4165 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec59007_951_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 719) ec59007_951_1_910) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1568 ec59007_951_1_1481) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3677 p (ec59007_951_1_3701 p)

private theorem ec59007_951_1_4166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1568 ec59007_951_1_1481) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4165 p ec59007_951_1_639.2

private theorem ec59007_951_1_4172 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1570 p) (ec59007_951_1_1487 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1679 ec59007_951_1_2259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3509 p (ec59007_951_1_3839 p)

private theorem ec59007_951_1_4176 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 24)) ec59007_951_1_2097) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2097 Bool.false (nat_lit 24) (ec59007_951_1_4166 p)

private theorem ec59007_951_1_4187 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2102 ec59007_951_1_2127) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2102 ec59007_951_1_2127 Bool.false Bool.false (ec59007_951_1_4176 p)

private theorem ec59007_951_1_4201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2166 ec59007_951_1_1828) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4164 p (ec59007_951_1_3188 p)

private theorem ec59007_951_1_4206 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1679 ec59007_951_1_2259) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4172 p (ec59007_951_1_3186 p)

private theorem ec59007_951_1_4207 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec59007_951_1_2998 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_351 p) ec59007_951_1_98) (Nat.add ec59007_951_1_1355 ec59007_951_1_1419) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3774 p (ec59007_951_1_3696 p)

private theorem ec59007_951_1_4211 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1410 ec59007_951_1_1474) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3776 p (ec59007_951_1_3700 p)

private theorem ec59007_951_1_4212 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1410 ec59007_951_1_1474) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4211 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_951_1_4224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2540) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2540 Bool.false (nat_lit 6399) (ec59007_951_1_4201 p)

private theorem ec59007_951_1_4225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2546) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2546 Bool.false (nat_lit 6399) (ec59007_951_1_4206 p)

private theorem ec59007_951_1_4227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 41861)) ec59007_951_1_2062) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2062 Bool.true (nat_lit 41861) (ec59007_951_1_4212 p)

private theorem ec59007_951_1_4228 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_90 ec59007_951_1_573 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2224 ec59007_951_1_1703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3958 p (ec59007_951_1_3435 p)

private theorem ec59007_951_1_4229 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2224 ec59007_951_1_1703) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4228 p ec59007_951_1_647

private theorem ec59007_951_1_4239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2553 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2545 ec59007_951_1_2553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2545 ec59007_951_1_2553 Bool.false Bool.false (ec59007_951_1_4224 p)

private theorem ec59007_951_1_4240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec59007_951_1_327 ec59007_951_1_950 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1385 ec59007_951_1_1455) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3790 p (ec59007_951_1_3731 p)

private theorem ec59007_951_1_4241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1385 ec59007_951_1_1455) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4240 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec59007_951_1_4256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 3690987263)) ec59007_951_1_2533) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2533 Bool.false (nat_lit 3690987263) (ec59007_951_1_4229 p)

private theorem ec59007_951_1_4258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2729 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2071 ec59007_951_1_2729) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2071 ec59007_951_1_2729 Bool.true Bool.false (ec59007_951_1_4227 p)

private theorem ec59007_951_1_4261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 1225523114)) ec59007_951_1_2031) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2031 Bool.true (nat_lit 1225523114) (ec59007_951_1_4241 p)

private theorem ec59007_951_1_4271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_912 p) (ec59007_951_1_1726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1947 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3593 p (ec59007_951_1_3893 p)

private theorem ec59007_951_1_4276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec59007_951_1_281 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec59007_951_1_102 p) ec59007_951_1_284) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1514 ec59007_951_1_2243) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3704 p (ec59007_951_1_3833 p)

private theorem ec59007_951_1_4279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2664 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2055 ec59007_951_1_2664) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2055 ec59007_951_1_2664 Bool.true Bool.false (ec59007_951_1_4261 p)

private theorem ec59007_951_1_4285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1578 p) (ec59007_951_1_1503 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2144 ec59007_951_1_1722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4026 p (ec59007_951_1_3402 p)

private theorem ec59007_951_1_4291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2267 ec59007_951_1_2330) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3850 p (ec59007_951_1_3713 p)

private theorem ec59007_951_1_4292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1514 ec59007_951_1_2243) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4276 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec59007_951_1_102 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec59007_951_1_243 p) (ec59007_951_1_102 p) (ec59007_951_1_482 (ec59007_951_1_243 p) ec59007_951_1_633 (ec59007_951_1_354 (ec59007_951_1_104 p) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (OAI.NumberTheory.ABC.Effective.Params.s p)).2 (ec59007_951_1_3064 p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec59007_951_1_1062 p)))

private theorem ec59007_951_1_4294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1376 ec59007_951_1_1909) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3897 p (ec59007_951_1_3645 p)

private theorem ec59007_951_1_4309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 255)) ec59007_951_1_2509) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2509 Bool.true (nat_lit 255) (ec59007_951_1_4292 p)

private theorem ec59007_951_1_4311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 100663295)) ec59007_951_1_2223) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2223 Bool.true (nat_lit 100663295) (ec59007_951_1_4294 p)

private theorem ec59007_951_1_4322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_1423 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2518 ec59007_951_1_1423) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2518 ec59007_951_1_1423 Bool.true Bool.true (ec59007_951_1_4309 p)

private theorem ec59007_951_1_4324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2144 ec59007_951_1_1722) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4285 p (ec59007_951_1_3188 p)

private theorem ec59007_951_1_4325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2469 ec59007_951_1_2084) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3276 p (ec59007_951_1_4163 p)

private theorem ec59007_951_1_4340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2505) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2505 Bool.false (nat_lit 16777215) (ec59007_951_1_4324 p)

private theorem ec59007_951_1_4350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_854 p) (ec59007_951_1_1726 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1912 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3775 p (ec59007_951_1_3893 p)

private theorem ec59007_951_1_4363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1560 ec59007_951_1_1674) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4011 p (ec59007_951_1_3613 p)

private theorem ec59007_951_1_4370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2576 ec59007_951_1_2401) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4096 p (ec59007_951_1_3488 p)

private theorem ec59007_951_1_4377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec59007_951_1_944 p) (ec59007_951_1_424 p (ec59007_951_1_485 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1496 ec59007_951_1_2164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3678 p (ec59007_951_1_3996 p)

private theorem ec59007_951_1_4378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1496 ec59007_951_1_2164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4377 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_mul_rules_q842 Bool.false (ec59007_951_1_167 p) (ec59007_951_1_288 p)).2 (ec59007_951_1_1647 p))

private theorem ec59007_951_1_4379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2155 Bool.false (nat_lit 6399) (ec59007_951_1_4363 p)

private theorem ec59007_951_1_4381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2265 ec59007_951_1_1459) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3931 p (ec59007_951_1_3792 p)

private theorem ec59007_951_1_4390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2471) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2471 Bool.false (nat_lit 6399) (ec59007_951_1_4378 p)

private theorem ec59007_951_1_4391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2788 ec59007_951_1_2871) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2788 ec59007_951_1_2871 Bool.false Bool.false (ec59007_951_1_4370 p)

private theorem ec59007_951_1_4402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2822 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2516 ec59007_951_1_2822) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2516 ec59007_951_1_2822 Bool.true Bool.true (ec59007_951_1_4381 p)

private theorem ec59007_951_1_4405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2171 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2487 ec59007_951_1_2171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2487 ec59007_951_1_2171 Bool.false Bool.false (ec59007_951_1_4390 p)

private theorem ec59007_951_1_4432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_892 p) (ec59007_951_1_424 p (ec59007_951_1_281 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1449 ec59007_951_1_2110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3703 p (ec59007_951_1_4072 p)

private theorem ec59007_951_1_4436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec59007_951_1_1133 p) (ec59007_951_1_694 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1718 ec59007_951_1_2006) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3439 p (ec59007_951_1_4207 p)

private theorem ec59007_951_1_4437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1718 ec59007_951_1_2006) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4436 p (ec59007_951_1_2713 p)

private theorem ec59007_951_1_4449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2391) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2391 Bool.false (nat_lit 6399) (ec59007_951_1_4437 p)

private theorem ec59007_951_1_4452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec59007_951_1_98 ec59007_951_1_598 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1407 ec59007_951_1_2118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3736 p (ec59007_951_1_4090 p)

private theorem ec59007_951_1_4453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_1407 ec59007_951_1_2118) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4452 p ec59007_951_1_643

private theorem ec59007_951_1_4454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2326 ec59007_951_1_2092) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3619 p (ec59007_951_1_4144 p)

private theorem ec59007_951_1_4462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.mul (Nat.succ (nat_lit 6399)) ec59007_951_1_2405) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3004 p ec59007_951_1_2405 Bool.false (nat_lit 6399) (ec59007_951_1_4453 p)

private theorem ec59007_951_1_4479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_1449 ec59007_951_1_2110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4432 p ((ec59007_951_1_691 p).2.2.2.2.2.2.2.2.2.2.1 (ec59007_951_1_3204 p))

private theorem ec59007_951_1_4482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2388 ec59007_951_1_2688) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3490 p (ec59007_951_1_4291 p)

private theorem ec59007_951_1_4485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.mul (Nat.succ (nat_lit 16777215)) ec59007_951_1_2403) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2993 p ec59007_951_1_2403 Bool.false (nat_lit 16777215) (ec59007_951_1_4479 p)

private theorem ec59007_951_1_4489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2826 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2834 ec59007_951_1_2826) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2834 ec59007_951_1_2826 Bool.false Bool.false (ec59007_951_1_4482 p)

private theorem ec59007_951_1_4493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2742 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2431 ec59007_951_1_2742) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2431 ec59007_951_1_2742 Bool.false Bool.true (ec59007_951_1_4485 p)

private theorem ec59007_951_1_4510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2117 ec59007_951_1_2263) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4124 p (ec59007_951_1_3870 p)

private theorem ec59007_951_1_4522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2227 ec59007_951_1_2170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4014 p (ec59007_951_1_4042 p)

private theorem ec59007_951_1_4530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2334 ec59007_951_1_2676) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3691 p (ec59007_951_1_4325 p)

private theorem ec59007_951_1_4541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2518 ec59007_951_1_1423) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4322 p (ec59007_951_1_3805 p)

private theorem ec59007_951_1_4549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2768 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2634 ec59007_951_1_2768) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2634 ec59007_951_1_2768 Bool.true Bool.true (ec59007_951_1_4541 p)

private theorem ec59007_951_1_4552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2470 ec59007_951_1_2650) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3277 p (ec59007_951_1_4510 p)

private theorem ec59007_951_1_4553 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2378 ec59007_951_1_2428) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3505 p (ec59007_951_1_4462 p)

private theorem ec59007_951_1_4571 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2196 ec59007_951_1_2542) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4025 p (ec59007_951_1_4256 p)

private theorem ec59007_951_1_4575 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2809 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2722 ec59007_951_1_2809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2722 ec59007_951_1_2809 Bool.false Bool.false (ec59007_951_1_4571 p)

private theorem ec59007_951_1_4588 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2102 ec59007_951_1_2127) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4187 p (ec59007_951_1_4148 p)

private theorem ec59007_951_1_4593 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2817 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2606 ec59007_951_1_2817) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2606 ec59007_951_1_2817 Bool.false Bool.false (ec59007_951_1_4588 p)

private theorem ec59007_951_1_4598 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2591 ec59007_951_1_2513) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4044 p (ec59007_951_1_4340 p)

private theorem ec59007_951_1_4608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2622 ec59007_951_1_2415) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3925 p (ec59007_951_1_4449 p)

private theorem ec59007_951_1_4621 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2562 ec59007_951_1_2238) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4159 p (ec59007_951_1_4311 p)

private theorem ec59007_951_1_4625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2545 ec59007_951_1_2553) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4239 p (ec59007_951_1_4225 p)

private theorem ec59007_951_1_4628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2327 ec59007_951_1_2653) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3748 p (ec59007_951_1_4522 p)

private theorem ec59007_951_1_4629 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2868 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2807 ec59007_951_1_2868) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2807 ec59007_951_1_2868 Bool.false Bool.false (ec59007_951_1_4625 p)

private theorem ec59007_951_1_4700 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2055 ec59007_951_1_2664) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4279 p (ec59007_951_1_4454 p)

private theorem ec59007_951_1_4713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2487 ec59007_951_1_2171) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4405 p (ec59007_951_1_4379 p)

private theorem ec59007_951_1_4714 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2303 ec59007_951_1_2811) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3756 p (ec59007_951_1_4598 p)

private theorem ec59007_951_1_4718 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2862 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2877 ec59007_951_1_2862) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2877 ec59007_951_1_2862 Bool.false Bool.true (ec59007_951_1_4714 p)

private theorem ec59007_951_1_4745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2258 ec59007_951_1_2800) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3947 p (ec59007_951_1_4608 p)

private theorem ec59007_951_1_4753 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2071 ec59007_951_1_2729) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4258 p (ec59007_951_1_4553 p)

private theorem ec59007_951_1_4773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2834 ec59007_951_1_2826) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4489 p (ec59007_951_1_4530 p)

private theorem ec59007_951_1_4782 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2601 ec59007_951_1_2708) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4012 p (ec59007_951_1_4713 p)

private theorem ec59007_951_1_4789 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2431 ec59007_951_1_2742) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4493 p (ec59007_951_1_4621 p)

private theorem ec59007_951_1_4792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2606 ec59007_951_1_2817) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4593 p (ec59007_951_1_4552 p)

private theorem ec59007_951_1_4803 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2788 ec59007_951_1_2871) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4391 p (ec59007_951_1_4745 p)

private theorem ec59007_951_1_4804 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2722 ec59007_951_1_2809) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4575 p (ec59007_951_1_4628 p)

private theorem ec59007_951_1_4806 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_3014 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2927 ec59007_951_1_3014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2927 ec59007_951_1_3014 Bool.false Bool.true (ec59007_951_1_4804 p)

private theorem ec59007_951_1_4807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2972 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2969 ec59007_951_1_2972) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2969 ec59007_951_1_2972 Bool.false Bool.false (ec59007_951_1_4803 p)

private theorem ec59007_951_1_4810 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2516 ec59007_951_1_2822) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4402 p (ec59007_951_1_4753 p)

private theorem ec59007_951_1_4812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_2903 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2893 ec59007_951_1_2903) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_2893 ec59007_951_1_2903 Bool.true Bool.false (ec59007_951_1_4810 p)

private theorem ec59007_951_1_4816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2634 ec59007_951_1_2768) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4549 p (ec59007_951_1_4700 p)

private theorem ec59007_951_1_4818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_2964 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2890 ec59007_951_1_2964) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_2890 ec59007_951_1_2964 Bool.true Bool.false (ec59007_951_1_4816 p)

private theorem ec59007_951_1_4854 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2807 ec59007_951_1_2868) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4629 p (ec59007_951_1_4782 p)

private theorem ec59007_951_1_4868 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2877 ec59007_951_1_2862) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4718 p (ec59007_951_1_4789 p)

private theorem ec59007_951_1_4876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2890 ec59007_951_1_2964) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4818 p (ec59007_951_1_4773 p)

private theorem ec59007_951_1_4877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) ec59007_951_1_3103 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_2988 p ec59007_951_1_3065 ec59007_951_1_3103 Bool.true Bool.true (ec59007_951_1_4876 p)

private theorem ec59007_951_1_4879 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2893 ec59007_951_1_2903) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4812 p (ec59007_951_1_4792 p)

private theorem ec59007_951_1_4880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) ec59007_951_1_3109 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3000 p ec59007_951_1_3041 ec59007_951_1_3109 Bool.true Bool.false (ec59007_951_1_4879 p)

private theorem ec59007_951_1_4893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_2969 ec59007_951_1_2972) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4807 p (ec59007_951_1_4854 p)

private theorem ec59007_951_1_4898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_2927 ec59007_951_1_3014) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4806 p (ec59007_951_1_4868 p)

private theorem ec59007_951_1_4913 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2998 p) (Nat.add ec59007_951_1_3041 ec59007_951_1_3109) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4880 p (ec59007_951_1_4893 p)

private theorem ec59007_951_1_4914 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_2984 p) (Nat.add ec59007_951_1_3065 ec59007_951_1_3103) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4877 p (ec59007_951_1_4898 p)

private theorem ec59007_951_1_4915 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_944 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3857 p (ec59007_951_1_4913 p)

private theorem ec59007_951_1_4916 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec59007_951_1_1744 p (ec59007_951_1_912 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec59007_951_1_1744 p (ec59007_951_1_912 p)) (ec59007_951_1_1755 p) (ec59007_951_1_944 p) (ec59007_951_1_1809 p (ec59007_951_1_912 p) (ec59007_951_1_3189 p)) (ec59007_951_1_4915 p)

private theorem ec59007_951_1_4917 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_912 p) (ec59007_951_1_1726 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1740 p (ec59007_951_1_912 p) (ec59007_951_1_4916 p)

private theorem ec59007_951_1_4918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_892 p) (ec59007_951_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3918 p (ec59007_951_1_4914 p)

private theorem ec59007_951_1_4919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), ec59007_951_1_1744 p (ec59007_951_1_854 p) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (ec59007_951_1_1744 p (ec59007_951_1_854 p)) (ec59007_951_1_1755 p) (ec59007_951_1_892 p) (ec59007_951_1_1809 p (ec59007_951_1_854 p) (ec59007_951_1_3189 p)) (ec59007_951_1_4918 p)

private theorem ec59007_951_1_4920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec59007_951_1_854 p) (ec59007_951_1_1726 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_1740 p (ec59007_951_1_854 p) (ec59007_951_1_4919 p)

private theorem ec59007_951_1_4923 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1947 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4271 p (ec59007_951_1_4917 p)

private theorem ec59007_951_1_4924 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2418) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2418 Bool.true (nat_lit 3276799) (ec59007_951_1_4923 p)

private theorem ec59007_951_1_4925 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) ec59007_951_1_2413 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2441 ec59007_951_1_2413) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3144 p ec59007_951_1_2441 ec59007_951_1_2413 Bool.true Bool.true (ec59007_951_1_4924 p)

private theorem ec59007_951_1_4926 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_1912 ec59007_951_1_1866) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4350 p (ec59007_951_1_4920 p)

private theorem ec59007_951_1_4927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.mul (Nat.succ (nat_lit 3276799)) ec59007_951_1_2393) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_3142 p ec59007_951_1_2393 Bool.true (nat_lit 3276799) (ec59007_951_1_4926 p)

private theorem ec59007_951_1_4932_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec59007_951_1_3137 p) (Nat.add ec59007_951_1_2441 ec59007_951_1_2413) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec59007_951_1_4925 p (ec59007_951_1_4927 p)

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ABC.Effective.Price
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842_oai := @OAI.NumberTheory.ABC.Effective.Price.ec59007_951_1_4932_q842_oai
