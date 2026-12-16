-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:52:38.54918+00:00
-- url     : https://prove2.me/submissions/c50f6c53-47e6-4981-97c4-c80fd8db49c9

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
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
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_18.hex_73.Def_OAIQ842AE015
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_29.hex_3f.Thm_OAI_NumberTheory_ABC_Effective_Params_prime_hi_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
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
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Congruence bridge for padded masks

For small masks `x` and `y` congruent modulo `ℓ^s`, write `x⁻¹ * y`
as a word with small shifts divisible by `ℓ` as in `IntegralWord`.
Each letter gives a Hermite move on a repeated box whose matrix
reduces to the identity. Conjugation by `IdTrip.rematch` removes the
node offsets and lets us compose the repairs using bounds on
individual shifts alone. This gives the padded version of the
congruence bridge in §9.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport
open scoped Pointwise
open Real (log)
open BoxAux Hermite

/-! ## Batching and composition -/

/-! ## The padded list -/

section

variable {p : Params} {L : ℝ} {m ν : ℕ}

private theorem ec83087_3436_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 26426744844060301718156) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 26426744844060301718156) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 26426744844060301718156) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_80 (ec83087_3436_1_215 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)

private theorem ec83087_3436_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_3436_1_216 p L)

private theorem ec83087_3436_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_78 (ec83087_3436_1_213 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_78 (ec83087_3436_1_11 p) (ec83087_3436_1_213 p L) (ec83087_3436_1_220 p L)

private theorem ec83087_3436_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_76 (ec83087_3436_1_211 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_76 (ec83087_3436_1_58 p) (ec83087_3436_1_211 p L) (ec83087_3436_1_232 p L)

private theorem ec83087_3436_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_75 (ec83087_3436_1_209 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_75 ec83087_3436_1_79 (ec83087_3436_1_209 p L) (ec83087_3436_1_233 p L)

private theorem ec83087_3436_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_74 (ec83087_3436_1_207 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_74 (ec83087_3436_1_70 p) (ec83087_3436_1_207 p L) (ec83087_3436_1_234 p L)

private theorem ec83087_3436_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_72 (ec83087_3436_1_206 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_72 (ec83087_3436_1_56 p) (ec83087_3436_1_206 p L) (ec83087_3436_1_235 p L)

private theorem ec83087_3436_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_71 (ec83087_3436_1_202 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_71 (ec83087_3436_1_69 p) (ec83087_3436_1_202 p L) (ec83087_3436_1_236 p L)

private theorem ec83087_3436_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_68 (ec83087_3436_1_201 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_68 (ec83087_3436_1_27 p) (ec83087_3436_1_201 p L) (ec83087_3436_1_237 p L)

private theorem ec83087_3436_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_63 (ec83087_3436_1_197 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_63 (ec83087_3436_1_66 p) (ec83087_3436_1_197 p L) (ec83087_3436_1_238 p L)

private theorem ec83087_3436_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_55 (ec83087_3436_1_192 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_55 (ec83087_3436_1_67 p) (ec83087_3436_1_192 p L) (ec83087_3436_1_242 p L)

private theorem ec83087_3436_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_51 (ec83087_3436_1_191 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_51 (ec83087_3436_1_31 p) (ec83087_3436_1_191 p L) (ec83087_3436_1_249 p L)

private theorem ec83087_3436_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_46 (ec83087_3436_1_180 p L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_46 (ec83087_3436_1_65 p) (ec83087_3436_1_180 p L) (ec83087_3436_1_255 p L)

private theorem ec83087_3436_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_45 (ec83087_3436_1_159 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_45 (ec83087_3436_1_54 p) (ec83087_3436_1_159 L) (ec83087_3436_1_260 p L)

private theorem ec83087_3436_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_44 (ec83087_3436_1_146 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_44 ec83087_3436_1_10 (ec83087_3436_1_146 L) (ec83087_3436_1_264 p L)

private theorem ec83087_3436_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) (Nat.mul (nat_lit 256) ec83087_3436_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_227 p L ec83087_3436_1_10 ec83087_3436_1_105 (nat_lit 256) (ec83087_3436_1_270 p L)

private theorem ec83087_3436_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10)) (Nat.mul (nat_lit 10) ec83087_3436_1_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_10 ec83087_3436_1_104 (nat_lit 10) (ec83087_3436_1_268 p L)

private theorem ec83087_3436_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_38 (ec83087_3436_1_141 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_38) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_38 ec83087_3436_1_9 (ec83087_3436_1_141 L) (ec83087_3436_1_269 p L)

private theorem ec83087_3436_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_36 (ec83087_3436_1_118 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_36 ec83087_3436_1_13 (ec83087_3436_1_118 L) (ec83087_3436_1_274 p L)

private theorem ec83087_3436_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_9 ec83087_3436_1_102 → @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) ec83087_3436_1_9 ec83087_3436_1_108 ec83087_3436_1_102 (ec83087_3436_1_273 p L)

private theorem ec83087_3436_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_13)) (Nat.mul (nat_lit 10) ec83087_3436_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_13 ec83087_3436_1_98 (nat_lit 10) (ec83087_3436_1_281 p L)

private theorem ec83087_3436_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_3436_1_80 ec83087_3436_1_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_217 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L) ec83087_3436_1_29 (ec83087_3436_1_96 L) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_218 p L ec83087_3436_1_29 ec83087_3436_1_12 (ec83087_3436_1_96 L) (ec83087_3436_1_280 p L)

private theorem ec83087_3436_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 26426744844060301718156) ec83087_3436_1_80 (ec83087_3436_1_215 p L)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_3436_1_80 ec83087_3436_1_14) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_219 p L ec83087_3436_1_14 ec83087_3436_1_53 (ec83087_3436_1_48 L) (ec83087_3436_1_287 p L)

private theorem ec83087_3436_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_3436_1_9) ec83087_3436_1_101 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_3436_1_216 p L) ec83087_3436_1_25 ec83087_3436_1_9 ec83087_3436_1_100 ec83087_3436_1_101 (ec83087_3436_1_284 p L)

private theorem ec83087_3436_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53)) (Nat.mul (nat_lit 594) ec83087_3436_1_91) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_223 p L ec83087_3436_1_53 ec83087_3436_1_91 (nat_lit 594) (ec83087_3436_1_293 p L)

private theorem ec83087_3436_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_107 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_222 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) ec83087_3436_1_97 ec83087_3436_1_107 (ec83087_3436_1_304 p L)

private theorem ec83087_3436_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_9 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_282 p L (ec83087_3436_1_276 p L)

private theorem ec83087_3436_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_108 ec83087_3436_1_102) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_340 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_3436_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9)) (Nat.add ec83087_3436_1_100 ec83087_3436_1_101) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_294 p L (ec83087_3436_1_275 p L)

private theorem ec83087_3436_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_3436_1_216 p L) ec83087_3436_1_12 ec83087_3436_1_93 → @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_221 p L (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) ec83087_3436_1_12 ec83087_3436_1_153 ec83087_3436_1_93 (ec83087_3436_1_346 p L)

private theorem ec83087_3436_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_3436_1_53) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_3436_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_311 p L (ec83087_3436_1_272 p L)

private theorem ec83087_3436_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_97 ec83087_3436_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_350 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_3436_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), @Eq Real ec83087_3436_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_3436_1_25 ec83087_3436_1_9) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_349 p L (ec83087_3436_1_286 p L)

private theorem ec83087_3436_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_3436_1_216 p L) (Nat.add ec83087_3436_1_153 ec83087_3436_1_93) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (L : Real) ↦ ec83087_3436_1_372 p L (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

variable {P : PacketSys (G p.s ℤ)}
  (hL : p.X ^ 100 ≤ L) (hm : (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / (1 / p.X ^ 80) ^ 2)
  (fit : Fits p.s p.σ.a (1 / p.X ^ 80) p.q m ν)

include hL hm fit

variable (hP : P.Strong p.σ.a p.q)
include hP

omit fit hP hm hL in
private theorem ec83087_5791_1_39 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_140 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_39 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_143 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)

omit fit hP hm hL in
private theorem ec83087_5791_1_145 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_147 :
    ∀ (m n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false m x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe_q842 Bool.false Bool.false Bool.false

omit fit hP hm hL in
private theorem ec83087_5791_1_151 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

omit fit hP hm hL in
private theorem ec83087_5791_1_158 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_140 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_190 :
    ∀ (n : Nat) (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false n y) :=
  ec83087_5791_1_147 (nat_lit 0)

omit fit hP hm hL in
private theorem ec83087_5791_1_303 :
    ∀ (x y : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false x)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 64) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false y)) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) x) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 64) y) :=
  ec83087_5791_1_190 (nat_lit 64)

omit fit hP hm hL in
private theorem ec83087_5791_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_205 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_481 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_551 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_562 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_577 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s ec83087_5791_1_336 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_606 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s ec83087_5791_1_392 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_634 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_654 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_666 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_701 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_5791_1_336 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_940 :
    And (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_946 :
    @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_465 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_949 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))

omit fit hP hm hL in
private theorem ec83087_5791_1_956 :
    @LE.le Real Real.instLE ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule_q842 Bool.false)

omit fit hP hm hL in
private theorem ec83087_5791_1_964 :
    @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  ec83087_5791_1_940.1

omit fit hP hm hL in
private theorem ec83087_5791_1_965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_222 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_967 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_250 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_250) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_250 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_166 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_164 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1105 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_218)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_218 ((by decide +kernel))).2.2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1107 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_248 p) ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1109 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_969 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_208 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_205 p) → @LE.le Real Real.instLE (ec83087_5791_1_205 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_422 p ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Nat.cast Real Real.instNatCast (ec83087_5791_1_1223 p ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 (ec83087_5791_1_1223 p ℓ)).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1255 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1255 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1255 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1255 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1255 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1242 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_171 p) → @LE.le Real Real.instLE (ec83087_5791_1_171 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1269 p) → @LE.le Real Real.instLE (ec83087_5791_1_1269 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1283 p ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_1283 p ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1283 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1283 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1713 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1539 p m ℓ) → @LE.le Real Real.instLE (ec83087_5791_1_1539 p m ℓ) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1539 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1539 p m ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1539 p m ℓ) (ec83087_5791_1_154 ν)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_1746 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1747 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_335 ec83087_5791_1_1561 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1748 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1752 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_335 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561

omit fit hP hm hL in
private theorem ec83087_5791_1_1758 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1760 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_1744 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1775 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1744 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1744

omit fit hP hm hL in
private theorem ec83087_5791_1_1784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_196 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1793 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_174 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_196 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1799 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) ec83087_5791_1_196 (ec83087_5791_1_1630 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1802 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_174 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) ec83087_5791_1_174 (ec83087_5791_1_1616 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_249 ec83087_5791_1_1677 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1853 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_197 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1614 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1614 p) → @LE.le Real Real.instLE (ec83087_5791_1_1614 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_1614 p) ec83087_5791_1_197) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_1614 p) ec83087_5791_1_197 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_5791_1_1244 (ec83087_5791_1_1314 p)) (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_1244 (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 12))

omit fit hP hm hL in
private theorem ec83087_5791_1_1970 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_1971 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_144 m)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (ec83087_5791_1_1482 p m ℓ).1 (ec83087_5791_1_1240 p ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1

omit fit hP hm hL in
private theorem ec83087_5791_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_152 p) (ec83087_5791_1_1304 p) (ec83087_5791_1_1474 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1992 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1992 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p))) (@LE.le Real Real.instLE (ec83087_5791_1_1992 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_5791_1_1992 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_5791_1_1992 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2047 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_1378 p) (ec83087_5791_1_141 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1341 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1341 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_5791_1_141 p) (ec83087_5791_1_1378 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2064 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2068 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_638 ec83087_5791_1_1838 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2079 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_638 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2083 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838

omit fit hP hm hL in
private theorem ec83087_5791_1_2096 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2098 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2099 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2101 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2102 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2066

omit fit hP hm hL in
private theorem ec83087_5791_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_426 ec83087_5791_1_1915 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_366 ec83087_5791_1_1927 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2157 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2172 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2174 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2140 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2175 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2190 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_227 ec83087_5791_1_2013 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2206 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_227 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013

omit fit hP hm hL in
private theorem ec83087_5791_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_349 (ec83087_5791_1_2053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2424 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5791_1_1654 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5791_1_1521

omit fit hP hm hL in
private theorem ec83087_5791_1_2481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1417 p) (ec83087_5791_1_1315 p) (ec83087_5791_1_1377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2506 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_795 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2066 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_795) :=
  ec83087_5791_1_2096 ec83087_5791_1_280 ec83087_5791_1_795

omit fit hP hm hL in
private theorem ec83087_5791_1_2526 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  ec83087_5791_1_654 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2527 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  ec83087_5791_1_662 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2529 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_336 ec83087_5791_1_2310 :=
  ec83087_5791_1_577 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2531 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 d t :=
  ec83087_5791_1_551 ec83087_5791_1_2310

omit fit hP hm hL in
private theorem ec83087_5791_1_2540 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2561 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2530 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2530

omit fit hP hm hL in
private theorem ec83087_5791_1_2577 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_336 (ec83087_5791_1_2380 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_577 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2582 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_654 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2591 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_662 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2596 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_551 (ec83087_5791_1_2380 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2605 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2609 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2599 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2599 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2780 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) ec83087_5791_1_247 (ec83087_5791_1_2679 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2783 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_247 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 52) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 52) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 52) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_247 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_5791_1_1627 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_5791_1_1318 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_5791_1_280 (ec83087_5791_1_1318 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit fit hP hm hL in
private theorem ec83087_5791_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_554 (ec83087_5791_1_2759 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2945 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2947 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2951 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3045 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1921 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2048 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1921 p) → @LT.lt Real Real.instLT (ec83087_5791_1_2048 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1921 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2048 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_5791_1_1921 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_5791_1_2048 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1921 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2048 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1921 p) → @LE.le Real Real.instLE (ec83087_5791_1_2048 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1921 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2048 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_1921 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_2048 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1921 p) → @LE.le Real Real.instLE (ec83087_5791_1_1921 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2048 p) → @LE.le Real Real.instLE (ec83087_5791_1_2048 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1921 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2048 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1921 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2048 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_243 ec83087_5791_1_1284 :=
  ec83087_5791_1_1748 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747

omit fit hP hm hL in
private theorem ec83087_5791_1_3218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) ec83087_5791_1_66 (ec83087_5791_1_707 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) ec83087_5791_1_66 (ec83087_5791_1_1310 p) (ec83087_5791_1_707 p) (ec83087_5791_1_1809 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) ec83087_5791_1_137 (ec83087_5791_1_1436 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) ec83087_5791_1_137 (ec83087_5791_1_157 p) (ec83087_5791_1_1436 p) (ec83087_5791_1_1799 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_766 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842

omit fit hP hm hL in
private theorem ec83087_5791_1_3389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_562 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_606 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_666 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1242 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5791_1_969 p).1 (ec83087_5791_1_2047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_3430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_634 (ec83087_5791_1_3267 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3392 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3392 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3392 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_3697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_404 ec83087_5791_1_1545 :=
  ec83087_5791_1_2083 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068

omit fit hP hm hL in
private theorem ec83087_5791_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_3415 p) (ec83087_5791_1_158 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_188 ec83087_5791_1_1660 :=
  ec83087_5791_1_2157 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128

omit fit hP hm hL in
private theorem ec83087_5791_1_3774 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_210 ec83087_5791_1_1675 :=
  ec83087_5791_1_2123 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117

omit fit hP hm hL in
private theorem ec83087_5791_1_3807 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_84 ec83087_5791_1_812 :=
  ec83087_5791_1_1748 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108

omit fit hP hm hL in
private theorem ec83087_5791_1_3810 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_903 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198

omit fit hP hm hL in
private theorem ec83087_5791_1_3875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_251 (ec83087_5791_1_1750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_207 ec83087_5791_1_1280 :=
  ec83087_5791_1_2531 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529

omit fit hP hm hL in
private theorem ec83087_5791_1_4036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) (ec83087_5791_1_1107 p) (ec83087_5791_1_2481 p)) (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_207 (ec83087_5791_1_1327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_195 ec83087_5791_1_1281 :=
  ec83087_5791_1_2083 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697

omit fit hP hm hL in
private theorem ec83087_5791_1_4186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_80 ec83087_5791_1_862 :=
  ec83087_5791_1_2157 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764

omit fit hP hm hL in
private theorem ec83087_5791_1_4187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_111 ec83087_5791_1_744 :=
  ec83087_5791_1_2123 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774

omit fit hP hm hL in
private theorem ec83087_5791_1_4188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) ec83087_5791_1_24 (ec83087_5791_1_2044 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) ec83087_5791_1_24 (ec83087_5791_1_1314 p) (ec83087_5791_1_2044 p) (ec83087_5791_1_2780 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).1 (ec83087_5791_1_3760 p) ((ec83087_5791_1_965 p).1 (ec83087_5791_1_2047 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_388 (ec83087_5791_1_2063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_17 ec83087_5791_1_774 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).2.2.2.2.2.2.1 (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1627 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1318 p) (ec83087_5791_1_1627 p) ((ec83087_5791_1_1312 p).2.1 ((ec83087_5791_1_967 p).1 (ec83087_5791_1_2047 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1627 p) (ec83087_5791_1_1318 p) (ec83087_5791_1_2882 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4337 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_1 ec83087_5791_1_798 :=
  ec83087_5791_1_2531 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014

omit fit hP hm hL in
private theorem ec83087_5791_1_4353 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_126 ec83087_5791_1_898 :=
  ec83087_5791_1_2083 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111

omit fit hP hm hL in
private theorem ec83087_5791_1_4370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_1 ec83087_5791_1_798 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 (nat_lit 1)) :=
  ec83087_5791_1_2064 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353

omit fit hP hm hL in
private theorem ec83087_5791_1_4482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_172 (ec83087_5791_1_2430 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3410 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_170 ec83087_5791_1_1385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_136 ec83087_5791_1_860 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4699 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_72 ec83087_5791_1_786 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3410 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4701 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2081 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 ec83087_5791_1_72) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3389 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2930 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4792 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3430 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4699 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_4927 :
    @LT.lt Real Real.instLT ec83087_5791_1_1324 ec83087_5791_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (Nat.add ec83087_5791_1_875 ec83087_5791_1_690) ec83087_5791_1_1324 ec83087_5791_1_461 (Nat.mul (nat_lit 10) ec83087_5791_1_618) (Nat.mul (nat_lit 7) ec83087_5791_1_414) (ec83087_5791_1_1871 ec83087_5791_1_1289 ec83087_5791_1_618 (nat_lit 10) (ec83087_5791_1_1848 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1859 ec83087_5791_1_280 ec83087_5791_1_414 (nat_lit 7) (ec83087_5791_1_1834 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1841 ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_875 ec83087_5791_1_690 (ec83087_5791_1_1859 ec83087_5791_1_1289 ec83087_5791_1_545 (nat_lit 100) (ec83087_5791_1_1834 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1871 ec83087_5791_1_280 ec83087_5791_1_397 (nat_lit 70) (ec83087_5791_1_1848 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

omit fit hP hm hL in
private theorem ec83087_5791_1_5130 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_5791_1_227 ec83087_5791_1_2013 (Nat.add ec83087_5791_1_943 ec83087_5791_1_1257) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (nat_lit 0) (ec83087_5791_1_306 ec83087_5791_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_2211) (ec83087_5791_1_2206 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2211 ec83087_5791_1_943 ec83087_5791_1_1257 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2211 ec83087_5791_1_620 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2211 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_2211) (ec83087_5791_1_2190 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2211 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_5791_1_280) ec83087_5791_1_1654 ec83087_5791_1_629 ec83087_5791_1_697 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_2211 ec83087_5791_1_280 ec83087_5791_1_340 (nat_lit 10000000000) (ec83087_5791_1_2206 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_5791_1_3810)) (ec83087_5791_1_2190 ec83087_5791_1_14 ec83087_5791_1_1654 ec83087_5791_1_903 ec83087_5791_1_2198) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1654 ec83087_5791_1_280 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_5791_1_1521)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5138 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_5791_1_1654 (ec83087_5791_1_205 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 ec83087_5791_1_5130

omit fit hP hm hL in
private theorem ec83087_5791_1_5139 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_205 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1654 (ec83087_5791_1_205 p) ec83087_5791_1_5130 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_5141 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_197) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1184 p).1 (ec83087_5791_1_5139 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 98085409592356419987663645644696289603194880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 98085409592356419987663645644696289603194880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 98085409592356419987663645644696289603194880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_5270 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_280 ec83087_5791_1_2601 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_2601) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5291 p m ν ℓ ec83087_5791_1_280 ec83087_5791_1_2601

omit fit hP hm hL in
private theorem ec83087_5791_1_5305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1283 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1260 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le_q842 Bool.false (ec83087_5791_1_1283 p ℓ) (ec83087_5791_1_1260 p) (OAI.NumberTheory.ABC.Effective.Params.prime_hi_q842 p ℓ) (ec83087_5791_1_1240 p ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 404) ec83087_5791_1_174 (ec83087_5791_1_1616 p) (Nat.add ec83087_5791_1_957 ec83087_5791_1_1259) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1310 p) (nat_lit 0) (ec83087_5791_1_265 ec83087_5791_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_1783 p)) (ec83087_5791_1_1793 p ec83087_5791_1_66 (ec83087_5791_1_1310 p) (ec83087_5791_1_707 p) (ec83087_5791_1_1809 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_1783 p) ec83087_5791_1_957 ec83087_5791_1_1259 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_1783 p) ec83087_5791_1_691 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_1783 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_152 p) (nat_lit 0) ec83087_5791_1_371 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_1783 p)) (ec83087_5791_1_1802 p (nat_lit 1) (ec83087_5791_1_152 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec83087_5791_1_3218 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 4004) ec83087_5791_1_196 (ec83087_5791_1_1630 p) (Nat.add ec83087_5791_1_1114 ec83087_5791_1_1264) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1304 p) (nat_lit 0) (ec83087_5791_1_290 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_1790 p)) (ec83087_5791_1_1784 p (nat_lit 1) (ec83087_5791_1_1304 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec83087_5791_1_3233 p)) (nat_lit 0) ((by decide +kernel)) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_1790 p) ec83087_5791_1_1114 ec83087_5791_1_1264 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_1790 p) ec83087_5791_1_928 Bool.false (nat_lit 999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_1790 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_157 p) (nat_lit 0) ec83087_5791_1_608 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_1790 p)) (ec83087_5791_1_1796 p ec83087_5791_1_137 (ec83087_5791_1_157 p) (ec83087_5791_1_1436 p) (ec83087_5791_1_1799 p)) (ec83087_5791_1_4036 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_1790 p) (ec83087_5791_1_273 p) (ec83087_5791_1_1304 p) ec83087_5791_1_894 ec83087_5791_1_400 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_1790 p) (ec83087_5791_1_157 p) ec83087_5791_1_640 (nat_lit 1000) (ec83087_5791_1_1784 p ec83087_5791_1_137 (ec83087_5791_1_157 p) (ec83087_5791_1_1436 p) (ec83087_5791_1_1799 p))) (ec83087_5791_1_1796 p (nat_lit 1) (ec83087_5791_1_1304 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004)) (ec83087_5791_1_3233 p)) (ec83087_5791_1_1109 p)))) (ec83087_5791_1_2028 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_1783 p) (ec83087_5791_1_281 p) (ec83087_5791_1_1310 p) ec83087_5791_1_576 ec83087_5791_1_693 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_1783 p) (ec83087_5791_1_152 p) ec83087_5791_1_382 (nat_lit 100) (ec83087_5791_1_1793 p (nat_lit 1) (ec83087_5791_1_152 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec83087_5791_1_3218 p))) (ec83087_5791_1_1802 p ec83087_5791_1_66 (ec83087_5791_1_1310 p) (ec83087_5791_1_707 p) (ec83087_5791_1_1809 p)) (ec83087_5791_1_1105 p))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3392 p m ν ℓ) (Nat.add ec83087_5791_1_1181 ec83087_5791_1_1648) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_3440 p m ν ℓ ec83087_5791_1_1181 ec83087_5791_1_1648 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3392 p m ν ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1805 p m ν ℓ) (nat_lit 0) ec83087_5791_1_1000 (ec83087_5791_1_3443 p m ν ℓ) (ec83087_5791_1_3430 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ)) ((ec83087_5791_1_1713 p m ν ℓ).1 (ec83087_5791_1_1971 p m ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 ν).1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3392 p m ν ℓ) (ec83087_5791_1_1965 p m ν ℓ) (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_1361 ec83087_5791_1_797 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3392 p m ν ℓ) ec83087_5791_1_280 (ec83087_5791_1_1805 p m ν ℓ) ec83087_5791_1_609 ec83087_5791_1_1024 (ec83087_5791_1_3389 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4699 p m ν ℓ)) (ec83087_5791_1_3389 p m ν ℓ ec83087_5791_1_172 (ec83087_5791_1_1805 p m ν ℓ) (ec83087_5791_1_2430 p m ν ℓ) (ec83087_5791_1_3395 p m ν ℓ))) (ec83087_5791_1_3430 p m ν ℓ ec83087_5791_1_72 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_786 (ec83087_5791_1_4482 p m ν ℓ)) (ec83087_5791_1_1970 p m ν ℓ))

omit fit hP hm hL in
private theorem ec83087_5791_1_5358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_1921 p) (ec83087_5791_1_2048 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1921 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2048 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_3045 p).2.2.2.2.2.2.2.2.2.2.1 ((ec83087_5791_1_3045 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 52) ec83087_5791_1_247 (ec83087_5791_1_2679 p) (Nat.add ec83087_5791_1_1116 ec83087_5791_1_1246) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1921 p) (nat_lit 0) (ec83087_5791_1_307 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2790 p)) (ec83087_5791_1_2785 p (nat_lit 1) (ec83087_5791_1_1921 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec83087_5791_1_4188 p)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2790 p) ec83087_5791_1_1116 ec83087_5791_1_1246 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2790 p) ec83087_5791_1_920 Bool.true (nat_lit 11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2790 p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1314 p) (nat_lit 0) ec83087_5791_1_546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2790 p)) (ec83087_5791_1_2783 p ec83087_5791_1_24 (ec83087_5791_1_1314 p) (ec83087_5791_1_2044 p) (ec83087_5791_1_2780 p)) (ec83087_5791_1_5141 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2790 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) (ec83087_5791_1_1314 p)) (ec83087_5791_1_1921 p) ec83087_5791_1_926 ec83087_5791_1_401 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2790 p) (ec83087_5791_1_1314 p) ec83087_5791_1_698 (nat_lit 12) (ec83087_5791_1_2785 p ec83087_5791_1_24 (ec83087_5791_1_1314 p) (ec83087_5791_1_2044 p) (ec83087_5791_1_2780 p))) (ec83087_5791_1_2783 p (nat_lit 1) (ec83087_5791_1_1921 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec83087_5791_1_4188 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_5791_1_1921 p) (ec83087_5791_1_1314 p) Bool.false (nat_lit 12) (nat_lit 0) (ec83087_5791_1_1907 p))))) ((ec83087_5791_1_2043 p).2.1 ((ec83087_5791_1_1853 p).1 (ec83087_5791_1_4334 p))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2145 p m ν ℓ))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2145 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_2145 p m ν ℓ)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_465 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_946 (ec83087_5791_1_190 (nat_lit 0) ec83087_5791_1_280 (ec83087_5791_1_2081 p m ν ℓ) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_3267 p m ν ℓ) ec83087_5791_1_2005 ec83087_5791_1_280 (ec83087_5791_1_2081 p m ν ℓ) ec83087_5791_1_603 ec83087_5791_1_937 (ec83087_5791_1_4792 p m ν ℓ) (ec83087_5791_1_4701 p m ν ℓ) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_5791_1_5333 p m ν ℓ))))

omit fit hP hm hL in
private theorem ec83087_5791_1_5380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2521 (ec83087_5791_1_5241 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2521 (ec83087_5791_1_1308 p) (ec83087_5791_1_5241 p m ν ℓ) (ec83087_5791_1_5274 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) (Bool.or Bool.true Bool.true) :=
  ec83087_5791_1_2102 ec83087_5791_1_1607 ec83087_5791_1_2830 Bool.true Bool.true (ec83087_5791_1_2098 ec83087_5791_1_1541 Bool.true (nat_lit 12799) (ec83087_5791_1_2099 ec83087_5791_1_511 ec83087_5791_1_276 ec83087_5791_1_1032 ec83087_5791_1_1213 (ec83087_5791_1_2506 (nat_lit 69) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_146 ec83087_5791_1_1160 (nat_lit 100) (ec83087_5791_1_2079 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (Nat.add ec83087_5791_1_1408 ec83087_5791_1_1492) ec83087_5791_1_511 ec83087_5791_1_276 (Nat.mul (nat_lit 69) ec83087_5791_1_537) (Nat.mul (nat_lit 100) ec83087_5791_1_1004) (ec83087_5791_1_2181 ec83087_5791_1_280 ec83087_5791_1_537 (nat_lit 69) (ec83087_5791_1_2110 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2175 ec83087_5791_1_146 ec83087_5791_1_1004 (nat_lit 100) (ec83087_5791_1_2165 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2109 ec83087_5791_1_1408 ec83087_5791_1_1492 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2109 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_791 ec83087_5791_1_1045 (ec83087_5791_1_2175 ec83087_5791_1_280 ec83087_5791_1_678 (nat_lit 69) (ec83087_5791_1_2165 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2181 ec83087_5791_1_1289 ec83087_5791_1_907 (nat_lit 100) (ec83087_5791_1_2110 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2109 ec83087_5791_1_1390 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2109 ec83087_5791_1_1289 ec83087_5791_1_146 ec83087_5791_1_916 ec83087_5791_1_1056 (ec83087_5791_1_2165 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764) (ec83087_5791_1_2110 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_5791_1_2102 ec83087_5791_1_1651 ec83087_5791_1_2012 Bool.true Bool.false (ec83087_5791_1_2098 ec83087_5791_1_1598 Bool.true (nat_lit 99) (ec83087_5791_1_2099 ec83087_5791_1_430 ec83087_5791_1_278 ec83087_5791_1_992 ec83087_5791_1_1247 (ec83087_5791_1_2506 (nat_lit 20493) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_155 ec83087_5791_1_1230 (nat_lit 1280) (ec83087_5791_1_2079 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (Nat.add ec83087_5791_1_1495 ec83087_5791_1_1530) ec83087_5791_1_430 ec83087_5791_1_278 (Nat.mul (nat_lit 20493) ec83087_5791_1_631) (Nat.mul (nat_lit 1280) ec83087_5791_1_979) (ec83087_5791_1_1758 ec83087_5791_1_280 ec83087_5791_1_631 (nat_lit 20493) (ec83087_5791_1_1746 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1775 ec83087_5791_1_155 ec83087_5791_1_979 (nat_lit 1280) (ec83087_5791_1_1752 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1744 ec83087_5791_1_1495 ec83087_5791_1_1530 Bool.true Bool.false (ec83087_5791_1_1760 ec83087_5791_1_1403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1744 ec83087_5791_1_430 ec83087_5791_1_258 ec83087_5791_1_874 ec83087_5791_1_1087 (ec83087_5791_1_1775 ec83087_5791_1_280 ec83087_5791_1_676 (nat_lit 20493) (ec83087_5791_1_1752 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1758 ec83087_5791_1_153 ec83087_5791_1_787 (nat_lit 12800) (ec83087_5791_1_1746 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (Nat.add ec83087_5791_1_1490 ec83087_5791_1_1575) ec83087_5791_1_430 ec83087_5791_1_258 (Nat.mul (nat_lit 20493) ec83087_5791_1_588) (Nat.mul (nat_lit 12800) ec83087_5791_1_971) (ec83087_5791_1_2170 ec83087_5791_1_280 ec83087_5791_1_588 (nat_lit 20493) (ec83087_5791_1_2105 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2172 ec83087_5791_1_153 ec83087_5791_1_971 (nat_lit 12800) (ec83087_5791_1_2152 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2140 ec83087_5791_1_1490 ec83087_5791_1_1575 Bool.true Bool.false (ec83087_5791_1_2174 ec83087_5791_1_1429 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2140 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_789 ec83087_5791_1_978 (ec83087_5791_1_2172 ec83087_5791_1_280 ec83087_5791_1_643 (nat_lit 69) (ec83087_5791_1_2152 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2170 ec83087_5791_1_1289 ec83087_5791_1_857 (nat_lit 100) (ec83087_5791_1_2105 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_5791_1_2174 ec83087_5791_1_1509 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_2140 ec83087_5791_1_1339 ec83087_5791_1_256 ec83087_5791_1_1007 ec83087_5791_1_1176 (ec83087_5791_1_2172 ec83087_5791_1_1289 ec83087_5791_1_831 (nat_lit 594) (ec83087_5791_1_2152 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) (ec83087_5791_1_2170 ec83087_5791_1_153 ec83087_5791_1_1096 (nat_lit 256) (ec83087_5791_1_2105 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) ec83087_5791_1_964)))))) (ec83087_5791_1_1760 ec83087_5791_1_1461 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1744 ec83087_5791_1_259 ec83087_5791_1_155 ec83087_5791_1_1088 ec83087_5791_1_1059 (ec83087_5791_1_1775 ec83087_5791_1_153 ec83087_5791_1_825 (nat_lit 10) (ec83087_5791_1_1752 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (ec83087_5791_1_1746 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747) ec83087_5791_1_481)))))) (ec83087_5791_1_2098 ec83087_5791_1_1934 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2066 ec83087_5791_1_886 ec83087_5791_1_156 ec83087_5791_1_1621 ec83087_5791_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_5791_1_2066 ec83087_5791_1_279 ec83087_5791_1_155 ec83087_5791_1_1205 ec83087_5791_1_1206 (ec83087_5791_1_2096 ec83087_5791_1_146 ec83087_5791_1_1130 (nat_lit 10) (ec83087_5791_1_2064 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (ec83087_5791_1_2064 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (ec83087_5791_1_2079 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111) ec83087_5791_1_949)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5438 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_257 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) ec83087_5791_1_458 ec83087_5791_1_257 (Nat.mul (nat_lit 5865) ec83087_5791_1_883) (Nat.mul (nat_lit 256) ec83087_5791_1_1022) (ec83087_5791_1_2101 ec83087_5791_1_280 ec83087_5791_1_883 (nat_lit 5865) (ec83087_5791_1_2079 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353)) (ec83087_5791_1_2096 ec83087_5791_1_156 ec83087_5791_1_1022 (nat_lit 256) (ec83087_5791_1_2064 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111)) (nat_lit 499) ((by decide +kernel)) ec83087_5791_1_5398

omit fit hP hm hL in
private theorem ec83087_5791_1_5451 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_861 ec83087_5791_1_1089) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2530 ec83087_5791_1_458 ec83087_5791_1_257 ec83087_5791_1_861 ec83087_5791_1_1089 (ec83087_5791_1_2561 ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2527 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2540 ec83087_5791_1_156 ec83087_5791_1_760 (nat_lit 256) (ec83087_5791_1_2526 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014)) ec83087_5791_1_5438

omit fit hP hm hL in
private theorem ec83087_5791_1_5455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 ec83087_5791_1_1489 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2530 ec83087_5791_1_1409 ec83087_5791_1_1489 Bool.true Bool.false ec83087_5791_1_5451

omit fit hP hm hL in
private theorem ec83087_5791_1_5458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2451 (ec83087_5791_1_5231 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2451 (ec83087_5791_1_1601 p) (ec83087_5791_1_5231 p m ν ℓ) (ec83087_5791_1_5380 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_1601 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_2451) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_2451 (ec83087_5791_1_1601 p) (ec83087_5791_1_5231 p m ν ℓ) (ec83087_5791_1_5380 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  ec83087_5791_1_5455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2530 ec83087_5791_1_1396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2530 ec83087_5791_1_156 ec83087_5791_1_1693 ec83087_5791_1_822 ec83087_5791_1_1067 (ec83087_5791_1_2527 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014) (ec83087_5791_1_2526 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529) ec83087_5791_1_2424))

omit fit hP hm hL in
private theorem ec83087_5791_1_5528 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_1749 :=
  ec83087_5791_1_701 ec83087_5791_1_2310 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_1064) (ec83087_5791_1_2540 ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2526 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2561 ec83087_5791_1_1693 ec83087_5791_1_1064 (nat_lit 256) (ec83087_5791_1_2527 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529)) (nat_lit 0) ((by decide +kernel)) ec83087_5791_1_5511

omit fit hP hm hL in
private theorem ec83087_5791_1_5551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_861 ec83087_5791_1_1169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_861 ec83087_5791_1_1169 (ec83087_5791_1_2609 p ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2591 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2605 p ec83087_5791_1_1693 ec83087_5791_1_1067 (nat_lit 256) (ec83087_5791_1_2582 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p))) ec83087_5791_1_5528

omit fit hP hm hL in
private theorem ec83087_5791_1_5563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) ec83087_5791_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1442 ec83087_5791_1_1486 Bool.true Bool.false (ec83087_5791_1_5551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5597 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_1310 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_2387) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_2387 (ec83087_5791_1_1310 p) (ec83087_5791_1_5222 p m ν ℓ) (ec83087_5791_1_5458 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5600 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2387 (ec83087_5791_1_5222 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2387 (ec83087_5791_1_1310 p) (ec83087_5791_1_5222 p m ν ℓ) (ec83087_5791_1_5458 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5563 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1693 (ec83087_5791_1_410 p) ec83087_5791_1_1064 ec83087_5791_1_760 (ec83087_5791_1_2591 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)) (ec83087_5791_1_2582 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)) (ec83087_5791_1_5138 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_458 (ec83087_5791_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_701 (ec83087_5791_1_2380 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_822) (ec83087_5791_1_2605 p ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2582 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2609 p (ec83087_5791_1_410 p) ec83087_5791_1_822 (nat_lit 256) (ec83087_5791_1_2591 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_850 ec83087_5791_1_1144) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_850 ec83087_5791_1_1144 (ec83087_5791_1_2290 p ec83087_5791_1_280 ec83087_5791_1_548 (nat_lit 5865) (ec83087_5791_1_2269 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2293 p (ec83087_5791_1_410 p) ec83087_5791_1_990 (nat_lit 256) (ec83087_5791_1_2280 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_5657 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5682 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ (nat_lit 299)) ec83087_5791_1_1466) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2294 p ec83087_5791_1_1466 Bool.true (nat_lit 299) (ec83087_5791_1_5678 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5686 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) ec83087_5791_1_1523 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2281 p) ec83087_5791_1_1532 ec83087_5791_1_1523 Bool.true Bool.false (ec83087_5791_1_5682 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5686 p (ec83087_5791_1_2294 p ec83087_5791_1_1458 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2281 p) (ec83087_5791_1_538 p) (ec83087_5791_1_1379 p) ec83087_5791_1_1136 ec83087_5791_1_835 (ec83087_5791_1_2290 p (ec83087_5791_1_410 p) ec83087_5791_1_1052 (nat_lit 300) (ec83087_5791_1_2269 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p))) (ec83087_5791_1_2280 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)) (ec83087_5791_1_1191 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5745 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_504 (ec83087_5791_1_1435 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (Nat.add ec83087_5791_1_1532 ec83087_5791_1_1523) ec83087_5791_1_504 (ec83087_5791_1_1435 p) (Nat.mul (nat_lit 439875) ec83087_5791_1_674) (Nat.mul (nat_lit 64) ec83087_5791_1_804) (ec83087_5791_1_2293 p ec83087_5791_1_280 ec83087_5791_1_674 (nat_lit 439875) (ec83087_5791_1_2280 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7346224)) (ec83087_5791_1_4290 p))) (ec83087_5791_1_2290 p (ec83087_5791_1_1379 p) ec83087_5791_1_804 (nat_lit 64) (ec83087_5791_1_2269 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p))) (nat_lit 3) ((by decide +kernel)) (ec83087_5791_1_5705 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5751 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2358 (ec83087_5791_1_5182 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2358 (ec83087_5791_1_1672 p) (ec83087_5791_1_5182 p m ν ℓ) (ec83087_5791_1_5600 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5796 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1078 ec83087_5791_1_1194) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2951 p ec83087_5791_1_504 (ec83087_5791_1_1435 p) ec83087_5791_1_1078 ec83087_5791_1_1194 (ec83087_5791_1_2938 p ec83087_5791_1_280 ec83087_5791_1_880 (nat_lit 439875) (ec83087_5791_1_2928 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p))) (ec83087_5791_1_2947 p (ec83087_5791_1_1379 p) ec83087_5791_1_1170 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p))) (ec83087_5791_1_5745 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5809 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1553) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2945 p ec83087_5791_1_1553 Bool.true (nat_lit 9) (ec83087_5791_1_5796 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) ec83087_5791_1_1188 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_1608 ec83087_5791_1_1188 Bool.true Bool.true (ec83087_5791_1_5809 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5838 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_1608 ec83087_5791_1_1188) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5811 p (ec83087_5791_1_2945 p ec83087_5791_1_976 Bool.true (nat_lit 4370077) (ec83087_5791_1_2951 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2916 p)) (ec83087_5791_1_4744 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_5791_1_5898 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2333 (ec83087_5791_1_5173 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2333 (ec83087_5791_1_1928 p) (ec83087_5791_1_5173 p m ν ℓ) (ec83087_5791_1_5751 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_5940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_2065 ec83087_5791_1_1996 Bool.true Bool.true (ec83087_5791_1_2961 p ec83087_5791_1_1235 ec83087_5791_1_1653 Bool.false Bool.true (ec83087_5791_1_2945 p ec83087_5791_1_1154 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1100 (nat_lit 0) (ec83087_5791_1_2928 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2916 p)) ec83087_5791_1_956)) (ec83087_5791_1_2945 p ec83087_5791_1_1599 Bool.true (nat_lit 4095) (ec83087_5791_1_2951 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1245 ec83087_5791_1_991 (ec83087_5791_1_2938 p ec83087_5791_1_1289 ec83087_5791_1_1218 (nat_lit 10) (ec83087_5791_1_2928 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p))) (ec83087_5791_1_2947 p ec83087_5791_1_280 ec83087_5791_1_780 (nat_lit 7) (ec83087_5791_1_4744 p)) ec83087_5791_1_4927))) (ec83087_5791_1_5838 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1379 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) ec83087_5791_1_1576 (ec83087_5791_1_1379 p) (Nat.add ec83087_5791_1_1044 ec83087_5791_1_1267) (ec83087_5791_1_722 ec83087_5791_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1044 ec83087_5791_1_1267 (ec83087_5791_1_2930 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (ec83087_5791_1_2947 p ec83087_5791_1_1289 ec83087_5791_1_1201 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)))) (ec83087_5791_1_2928 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_5791_1_5940 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6030 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_2103 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_2262) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_2262 (ec83087_5791_1_2103 p) (ec83087_5791_1_5157 p m ν ℓ) (ec83087_5791_1_5898 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2262 (ec83087_5791_1_5157 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2262 (ec83087_5791_1_2103 p) (ec83087_5791_1_5157 p m ν ℓ) (ec83087_5791_1_5898 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534) (ec83087_5791_1_1379 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1316 p) ec83087_5791_1_280 ((ec83087_5791_1_1182 p).1 (ec83087_5791_1_5139 p))) (ec83087_5791_1_5999 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1316 p) ec83087_5791_1_534 (ec83087_5791_1_6060 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_1972 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_2229) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_2229 (ec83087_5791_1_1972 p) (ec83087_5791_1_5148 p m ν ℓ) (ec83087_5791_1_6032 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2229 (ec83087_5791_1_5148 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2229 (ec83087_5791_1_1972 p) (ec83087_5791_1_5148 p m ν ℓ) (ec83087_5791_1_6032 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_2103 p) ec83087_5791_1_3529 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1972 p) (ec83087_5791_1_2103 p)) (Nat.add ec83087_5791_1_3508 ec83087_5791_1_3529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5285 p m ν ℓ (ec83087_5791_1_1972 p) (ec83087_5791_1_2103 p) ec83087_5791_1_3508 ec83087_5791_1_3529 (ec83087_5791_1_6182 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2217 (ec83087_5791_1_5119 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2217 (ec83087_5791_1_3169 p) (ec83087_5791_1_5119 p m ν ℓ) (ec83087_5791_1_6183 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_3169 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 ec83087_5791_1_2217) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5278 p m ν ℓ ec83087_5791_1_2217 (ec83087_5791_1_3169 p) (ec83087_5791_1_5119 p m ν ℓ) (ec83087_5791_1_6183 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_3093 p) ec83087_5791_1_4282 → @Eq Real (ec83087_5791_1_3169 p) (ec83087_5791_1_3093 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3496 ec83087_5791_1_4282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5279 p m ν ℓ (ec83087_5791_1_3169 p) (ec83087_5791_1_3093 p) ec83087_5791_1_3496 ec83087_5791_1_4282 (ec83087_5791_1_6341 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2107 (ec83087_5791_1_5105 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2107 (ec83087_5791_1_362 p) (ec83087_5791_1_5105 p m ν ℓ) (ec83087_5791_1_6336 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_362 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 ec83087_5791_1_2107) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5278 p m ν ℓ ec83087_5791_1_2107 (ec83087_5791_1_362 p) (ec83087_5791_1_5105 p m ν ℓ) (ec83087_5791_1_6336 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6542 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1308 p)) ec83087_5791_1_3663 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_3463 ec83087_5791_1_3663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p) ec83087_5791_1_3463 ec83087_5791_1_3663 (ec83087_5791_1_6485 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6573 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2075 (ec83087_5791_1_5077 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2075 (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_5077 p m ν ℓ) (ec83087_5791_1_6483 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6576 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_1317 p ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 ec83087_5791_1_2075) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5278 p m ν ℓ ec83087_5791_1_2075 (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_5077 p m ν ℓ) (ec83087_5791_1_6483 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_1310 p) ec83087_5791_1_3599 → @LE.le Real Real.instLE (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_1310 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3451 ec83087_5791_1_3599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5295 p m ν ℓ (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_1310 p) ec83087_5791_1_3451 ec83087_5791_1_3599 (ec83087_5791_1_6576 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6639 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_2029 (ec83087_5791_1_5064 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_2029 (ec83087_5791_1_262 m) (ec83087_5791_1_5064 p m ν ℓ) (ec83087_5791_1_6573 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6690 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p))) (Nat.add ec83087_5791_1_3463 ec83087_5791_1_3663) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6542 p m ν ℓ (ec83087_5791_1_5278 p m ν ℓ ec83087_5791_1_2521 (ec83087_5791_1_1308 p) (ec83087_5791_1_5241 p m ν ℓ) (ec83087_5791_1_5274 p m ν ℓ))

omit fit hP hm hL in
private theorem ec83087_5791_1_6723 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1987 (ec83087_5791_1_4988 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1987 (ec83087_5791_1_152 p) (ec83087_5791_1_4988 p m ν ℓ) (ec83087_5791_1_6639 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6763 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_1601 p) ec83087_5791_1_3631 → @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4301 ec83087_5791_1_3631) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5290 p m ν ℓ (ec83087_5791_1_1501 p) (ec83087_5791_1_1601 p) ec83087_5791_1_4301 ec83087_5791_1_3631 (ec83087_5791_1_6690 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6794 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1964 (ec83087_5791_1_4971 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1964 (ec83087_5791_1_1299 p) (ec83087_5791_1_4971 p m ν ℓ) (ec83087_5791_1_6723 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1894 (ec83087_5791_1_4951 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1894 (ec83087_5791_1_157 p) (ec83087_5791_1_4951 p m ν ℓ) (ec83087_5791_1_6794 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6941 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1869 (ec83087_5791_1_4916 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1869 (ec83087_5791_1_1591 p m ℓ) (ec83087_5791_1_4916 p m ν ℓ) (ec83087_5791_1_6876 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6956 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LE.le Real Real.instLE (ec83087_5791_1_1317 p ℓ) (ec83087_5791_1_1310 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3451 ec83087_5791_1_3599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6625 p m ν ℓ (ec83087_5791_1_5597 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6972 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1972 p) (ec83087_5791_1_2103 p)) (Nat.add ec83087_5791_1_3508 ec83087_5791_1_3529) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6286 p m ν ℓ (ec83087_5791_1_6030 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6976 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5791_1_1601 p) (ec83087_5791_1_1501 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4301 ec83087_5791_1_3631) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6763 p m ν ℓ (ec83087_5791_1_5461 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_6987 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4301 ec83087_5791_1_3631) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6976 p m ν ℓ (ec83087_5791_1_4306 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6993 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1815 (ec83087_5791_1_4897 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1815 (ec83087_5791_1_1304 p) (ec83087_5791_1_4897 p m ν ℓ) (ec83087_5791_1_6941 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7001 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3451 ec83087_5791_1_3599) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6956 p m ν ℓ (ec83087_5791_1_5305 p ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7032 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ (nat_lit 644245094399)) ec83087_5791_1_4563) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5284 p m ν ℓ ec83087_5791_1_4563 Bool.false (nat_lit 644245094399) (ec83087_5791_1_6987 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4279) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5284 p m ν ℓ ec83087_5791_1_4279 Bool.false (nat_lit 9830399) (ec83087_5791_1_7001 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7057 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1776 (ec83087_5791_1_4877 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1776 (ec83087_5791_1_1845 p m ν ℓ) (ec83087_5791_1_4877 p m ν ℓ) (ec83087_5791_1_6993 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7097 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_4529 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4570 ec83087_5791_1_4529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5289 p m ν ℓ ec83087_5791_1_4570 ec83087_5791_1_4529 Bool.false Bool.false (ec83087_5791_1_7032 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7108 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1717 (ec83087_5791_1_4856 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1717 (ec83087_5791_1_1315 p) (ec83087_5791_1_4856 p m ν ℓ) (ec83087_5791_1_7057 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7179 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1680 (ec83087_5791_1_4820 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1680 (ec83087_5791_1_1417 p) (ec83087_5791_1_4820 p m ν ℓ) (ec83087_5791_1_7108 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1619 (ec83087_5791_1_4791 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1619 (ec83087_5791_1_289 ν) (ec83087_5791_1_4791 p m ν ℓ) (ec83087_5791_1_7179 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_1594) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_1594 (ec83087_5791_1_1316 p) (ec83087_5791_1_4758 p m ν ℓ) (ec83087_5791_1_7232 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1594 (ec83087_5791_1_4758 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1594 (ec83087_5791_1_1316 p) (ec83087_5791_1_4758 p m ν ℓ) (ec83087_5791_1_7232 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1547 (ec83087_5791_1_4723 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1547 (ec83087_5791_1_1418 p) (ec83087_5791_1_4723 p m ν ℓ) (ec83087_5791_1_7273 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1510 (ec83087_5791_1_4681 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1510 (ec83087_5791_1_1301 p) (ec83087_5791_1_4681 p m ν ℓ) (ec83087_5791_1_7322 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1444 (ec83087_5791_1_4640 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1444 ec83087_5791_1_142 (ec83087_5791_1_4640 p m ν ℓ) (ec83087_5791_1_7384 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1424 (ec83087_5791_1_4617 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1424 ec83087_5791_1_146 (ec83087_5791_1_4617 p m ν ℓ) (ec83087_5791_1_7436 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7547 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1334 (ec83087_5791_1_4561 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1334 (ec83087_5791_1_1383 p) (ec83087_5791_1_4561 p m ν ℓ) (ec83087_5791_1_7491 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7579 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1300 (ec83087_5791_1_4511 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1300 ec83087_5791_1_150 (ec83087_5791_1_4511 p m ν ℓ) (ec83087_5791_1_7547 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7606 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1272 (ec83087_5791_1_4430 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1272 (ec83087_5791_1_1382 p) (ec83087_5791_1_4430 p m ν ℓ) (ec83087_5791_1_7579 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7643 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1229 (ec83087_5791_1_4311 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1229 (ec83087_5791_1_2035 p) (ec83087_5791_1_4311 p m ν ℓ) (ec83087_5791_1_7606 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7653 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @Eq Real (ec83087_5791_1_3169 p) (ec83087_5791_1_3093 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3496 ec83087_5791_1_4282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_6452 p m ν ℓ (ec83087_5791_1_6972 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7678 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1127 (ec83087_5791_1_4232 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1127 (ec83087_5791_1_363 p) (ec83087_5791_1_4232 p m ν ℓ) (ec83087_5791_1_7643 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3496 ec83087_5791_1_4282) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_7653 p m ν ℓ (ec83087_5791_1_5358 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7710 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_1068 (ec83087_5791_1_4061 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_1068 (ec83087_5791_1_1381 p) (ec83087_5791_1_4061 p m ν ℓ) (ec83087_5791_1_7678 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7741 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4525) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5284 p m ν ℓ ec83087_5791_1_4525 Bool.false (nat_lit 9830399) (ec83087_5791_1_7703 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7746 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2184 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 ec83087_5791_1_811) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5278 p m ν ℓ ec83087_5791_1_811 (ec83087_5791_1_2184 p m ν ℓ) (ec83087_5791_1_3691 p m ν ℓ) (ec83087_5791_1_7710 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7747 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_811 (ec83087_5791_1_3691 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_811 (ec83087_5791_1_2184 p m ν ℓ) (ec83087_5791_1_3691 p m ν ℓ) (ec83087_5791_1_7710 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7784 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_5791_1_2184 p m ν ℓ))) (Nat.mul (nat_lit 65536) ec83087_5791_1_2800) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5288 p m ν ℓ (ec83087_5791_1_2184 p m ν ℓ) ec83087_5791_1_2800 (nat_lit 65536) (ec83087_5791_1_7746 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7785 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_667 (ec83087_5791_1_3477 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_667 (ec83087_5791_1_410 p) (ec83087_5791_1_3477 p m ν ℓ) (ec83087_5791_1_7747 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_418 (ec83087_5791_1_3004 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_418 (ec83087_5791_1_1379 p) (ec83087_5791_1_3004 p m ν ℓ) (ec83087_5791_1_7785 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7818 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_2341 p m ν ℓ) ec83087_5791_1_3756 → @LT.lt Real Real.instLT (ec83087_5791_1_2224 p m ν ℓ) (ec83087_5791_1_2341 p m ν ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2828 ec83087_5791_1_3756) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5287 p m ν ℓ (ec83087_5791_1_2224 p m ν ℓ) (ec83087_5791_1_2341 p m ν ℓ) ec83087_5791_1_2828 ec83087_5791_1_3756 (ec83087_5791_1_7784 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7843 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_178 (ec83087_5791_1_2519 p m ν ℓ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_178 ec83087_5791_1_1289 (ec83087_5791_1_2519 p m ν ℓ) (ec83087_5791_1_7816 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7867 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ) ec83087_5791_1_47 ec83087_5791_1_871 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5272 p m ν ℓ ec83087_5791_1_47 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_871 (ec83087_5791_1_7843 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7869 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (ec83087_5791_1_2145 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 ec83087_5791_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ ec83087_5791_1_47 (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_871 (ec83087_5791_1_7843 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7893 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_2556 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5271 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 98085409592356419987663645644696289603194880)) (ec83087_5791_1_7867 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7894 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 98085409592356419987663645644696289603194880) ec83087_5791_1_2556 (ec83087_5791_1_5259 p m ν ℓ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_2556 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5278 p m ν ℓ (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 98085409592356419987663645644696289603194880)) (ec83087_5791_1_7867 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7897 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_451 ec83087_5791_1_2668 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2648 ec83087_5791_1_2668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5285 p m ν ℓ (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_451 ec83087_5791_1_2648 ec83087_5791_1_2668 (ec83087_5791_1_7869 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec83087_5791_1_280)) (Nat.mul (nat_lit 18446744073709551616) ec83087_5791_1_2583) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5288 p m ν ℓ ec83087_5791_1_280 ec83087_5791_1_2583 (nat_lit 18446744073709551616) (ec83087_5791_1_7894 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7920 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_5791_1_280) (Nat.mul (nat_lit 1048576) ec83087_5791_1_2601) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5302 p m ν ℓ (nat_lit 1048576) (ec83087_5791_1_7893 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_7944 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (ec83087_5791_1_1316 p) ec83087_5791_1_3121 → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2672 ec83087_5791_1_3121) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5287 p m ν ℓ ec83087_5791_1_534 (ec83087_5791_1_1316 p) ec83087_5791_1_2672 ec83087_5791_1_3121 (ec83087_5791_1_7919 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8188 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4570 ec83087_5791_1_4529) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_7097 p m ν ℓ (ec83087_5791_1_7741 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8198 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_4807 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4869 ec83087_5791_1_4807) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5289 p m ν ℓ ec83087_5791_1_4869 ec83087_5791_1_4807 Bool.false Bool.true (ec83087_5791_1_8188 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2672 ec83087_5791_1_3121) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_7944 p m ν ℓ (ec83087_5791_1_7272 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2672 ec83087_5791_1_3121) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8279 p m ν ℓ (ec83087_5791_1_6062 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_8382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ (nat_lit 1329305177114542079999998)) ec83087_5791_1_3924) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5284 p m ν ℓ ec83087_5791_1_3924 Bool.true (nat_lit 1329305177114542079999998) (ec83087_5791_1_8373 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_4666 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3935 ec83087_5791_1_4666) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5289 p m ν ℓ ec83087_5791_1_3935 ec83087_5791_1_4666 Bool.true Bool.true (ec83087_5791_1_8382 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_5270 p m ν ℓ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2145 p m ν ℓ) ec83087_5791_1_451) (Nat.add ec83087_5791_1_2648 ec83087_5791_1_2668) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_7897 p m ν ℓ (ec83087_5791_1_7920 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), @LT.lt Real Real.instLT (ec83087_5791_1_2224 p m ν ℓ) (ec83087_5791_1_2341 p m ν ℓ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2828 ec83087_5791_1_3756) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_7818 p m ν ℓ (ec83087_5791_1_8401 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8543 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_2828 ec83087_5791_1_3756) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8540 p m ν ℓ (ec83087_5791_1_5359 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8546 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.mul (Nat.succ (nat_lit 9830399)) ec83087_5791_1_4172) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5284 p m ν ℓ ec83087_5791_1_4172 Bool.true (nat_lit 9830399) (ec83087_5791_1_8543 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8552 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_4291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4189 ec83087_5791_1_4291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5289 p m ν ℓ ec83087_5791_1_4189 ec83087_5791_1_4291 Bool.true Bool.false (ec83087_5791_1_8546 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8580 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4189 ec83087_5791_1_4291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8552 p m ν ℓ (ec83087_5791_1_7043 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8626 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_3935 ec83087_5791_1_4666) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8389 p m ν ℓ (ec83087_5791_1_8580 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8642 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_4869 ec83087_5791_1_4807) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_8198 p m ν ℓ (ec83087_5791_1_8626 p m ν ℓ)

omit fit hP hm hL in
private theorem ec83087_5791_1_8643_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) ec83087_5791_1_5137 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_5270 p m ν ℓ) (Nat.add ec83087_5791_1_5129 ec83087_5791_1_5137) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) ↦ ec83087_5791_1_5289 p m ν ℓ ec83087_5791_1_5129 ec83087_5791_1_5137 Bool.true Bool.false (ec83087_5791_1_8642 p m ν ℓ)

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8643_q842_oai
