-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:55:07.469103+00:00
-- url     : https://prove2.me/submissions/c91bed09-f838-41d5-ac3c-7695642903af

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
import Theorems.hex_f0.hex_e2.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_5791_1_9112_q842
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
import Theorems.hex_5c.hex_ee.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_weaken_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_cf.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules_q842
import Theorems.hex_4e.hex_eb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_add_rule_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_dd.hex_9b.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareLe_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_de.hex_35.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_one_rule_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_a9.hex_e8.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_nat_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_a6.hex_20.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revEq_q842
import Theorems.hex_38.hex_56.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLe_q842
import Theorems.hex_21.hex_9a.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_skipGuard_q842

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
private theorem ec83087_5791_1_12 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 300) (instOfNatNat (nat_lit 300))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1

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
private theorem ec83087_5791_1_312 :
    ∀ (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@abs Real Real.lattice Real.instAddGroup (ec83087_5791_1_149 t)) :=
  fun (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842 Bool.false (ec83087_5791_1_149 t)).1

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
private theorem ec83087_5791_1_580 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_490 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_490 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_490

omit fit hP hm hL in
private theorem ec83087_5791_1_606 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s ec83087_5791_1_392 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_622 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_514 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_514 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_514

omit fit hP hm hL in
private theorem ec83087_5791_1_634 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_654 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_661 :
    ∀ (b c : Real), @LT.lt Real Real.instLT ec83087_5791_1_534 b → @LE.le Real Real.instLE b c → @LT.lt Real Real.instLT ec83087_5791_1_534 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_534

omit fit hP hm hL in
private theorem ec83087_5791_1_662 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_336 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_666 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_668 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec83087_5791_1_392) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 12) ec83087_5791_1_392 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 12) ec83087_5791_1_392

omit fit hP hm hL in
private theorem ec83087_5791_1_701 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_5791_1_336) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_5791_1_336 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_5791_1_336 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_5791_1_336

omit fit hP hm hL in
private theorem ec83087_5791_1_801 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 20) ec83087_5791_1_543 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 slots) k s → @LE.le Real Real.instLE x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_849 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_909 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s ec83087_5791_1_543 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_911 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_5791_1_543

omit fit hP hm hL in
private theorem ec83087_5791_1_918 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec83087_5791_1_543) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_5791_1_543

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
private theorem ec83087_5791_1_968 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_143 p ec83087_5791_1_166 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_969 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_164) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_151 p ec83087_5791_1_164 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_5791_1_222)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_222 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_965 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_166 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).2.1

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
private theorem ec83087_5791_1_1183 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_248 p) → @LE.le Real Real.instLE (ec83087_5791_1_248 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_5791_1_248 p) ec83087_5791_1_163 ((by decide +kernel))).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1189 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_248 p) ec83087_5791_1_163)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_163 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1183 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_5791_1_205 p) ec83087_5791_1_208)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_205 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1182 p).2.1

omit fit hP hm hL in
private theorem ec83087_5791_1_1330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1316 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_5791_1_1315 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1316 p))) (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1316 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1330 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_5791_1_1315 p))) (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).2

omit fit hP hm hL in
private theorem ec83087_5791_1_1378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_5791_1_1315 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1360 p).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1387 :
    ∀ (m : Nat), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec83087_5791_1_1270 (ec83087_5791_1_144 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_5791_1_1270 (ec83087_5791_1_144 m)) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 ec83087_5791_1_1270 (ec83087_5791_1_144 m)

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
private theorem ec83087_5791_1_1521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_5791_1_1271 ec83087_5791_1_169) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_5791_1_169) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_5791_1_169) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_5791_1_1271 ec83087_5791_1_169 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit fit hP hm hL in
private theorem ec83087_5791_1_1546 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) ec83087_5791_1_1270) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 2) ec83087_5791_1_280)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_5791_1_1270 ec83087_5791_1_280 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))

omit fit hP hm hL in
private theorem ec83087_5791_1_1703 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1316 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1316 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1316 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_5791_1_205 p) ec83087_5791_1_208 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1

omit fit hP hm hL in
private theorem ec83087_5791_1_1705 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1315 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_1315 p)).2.1 (ec83087_5791_1_1107 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_1709 :
    ∀ (m : Nat) (t : Int), @Eq Real (@HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule_q842 (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t)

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
private theorem ec83087_5791_1_1834 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1842 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_249 ec83087_5791_1_1677 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1844 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1848 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_249 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677

omit fit hP hm hL in
private theorem ec83087_5791_1_1849 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_187 ec83087_5791_1_1685 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1850 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_187 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685

omit fit hP hm hL in
private theorem ec83087_5791_1_1859 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_1871 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_1841 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1841

omit fit hP hm hL in
private theorem ec83087_5791_1_2028 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_152 p) (ec83087_5791_1_1304 p) (ec83087_5791_1_1474 p)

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
private theorem ec83087_5791_1_2071 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1889 m t) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1889 m t) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_154 ν) → @LE.le Real Real.instLE (ec83087_5791_1_154 ν) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_1889 m t) → @LE.le Real Real.instLE (ec83087_5791_1_1889 m t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1889 m t)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_154 ν)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1889 m t)))))))))) :=
  fun (m ν : Nat) (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)).2.2.2.2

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
private theorem ec83087_5791_1_2104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1355 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_248 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_12 p) (ec83087_5791_1_1376 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2105 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2110 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2111 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917687775048236426855004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917687775048236426855004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917687775048236426855004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_342 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2116 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_342 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2117 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_426 ec83087_5791_1_1915 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2123 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2125 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) ec83087_5791_1_387 (ec83087_5791_1_1924 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2128 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_366 ec83087_5791_1_1927 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2129 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) ec83087_5791_1_342 (ec83087_5791_1_1920 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2130 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917687775048236426855004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917687775048236426855004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917687775048236426855004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_387 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2134 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_347 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2147 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_347 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2150 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253554917687775048236426855004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253554917687775048236426855004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253554917687775048236426855004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_387 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2152 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_426 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915

omit fit hP hm hL in
private theorem ec83087_5791_1_2154 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619392016) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619392016) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619392016) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2157 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2163 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) ec83087_5791_1_347 (ec83087_5791_1_1926 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2165 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_366 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927

omit fit hP hm hL in
private theorem ec83087_5791_1_2166 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206468004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206468004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206468004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2170 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2140 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2140

omit fit hP hm hL in
private theorem ec83087_5791_1_2171 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2146 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2146 p)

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
private theorem ec83087_5791_1_2177 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2156 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2156 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2181 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_5791_1_2109 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_2109

omit fit hP hm hL in
private theorem ec83087_5791_1_2182 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2135 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2135 p)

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
private theorem ec83087_5791_1_2250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_353 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_353 (ec83087_5791_1_2051 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_349 (ec83087_5791_1_2053 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) ec83087_5791_1_408 (ec83087_5791_1_2052 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7346224) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7346224) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7346224) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_349 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064680004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064680004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064680004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_408 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17975337000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17975337000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17975337000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_353 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2282 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2282 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2282 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2275 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2275 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2275 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2281 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2281 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2281 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2348 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2168 m ν t) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2168 m ν t) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_2168 m ν t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_5791_1_2168 m ν t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2168 m ν t) → @LE.le Real Real.instLE (ec83087_5791_1_2168 m ν t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (ec83087_5791_1_144 m) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2168 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2168 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_144 m)))))))))) :=
  fun (m ν : Nat) (t : Int) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)).2.2.2.2

omit fit hP hm hL in
private theorem ec83087_5791_1_2424 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec83087_5791_1_1654) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_5791_1_1654 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_5791_1_1521

omit fit hP hm hL in
private theorem ec83087_5791_1_2441 :
    ∀ (m ν : Nat) (t : Int), And (@LE.le Real Real.instLE (ec83087_5791_1_2393 m ν t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2393 m ν t) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2393 m ν t)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_2393 m ν t) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2393 m ν t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_5791_1_2393 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))))) (@LE.le Real Real.instLE (ec83087_5791_1_2393 m ν t) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_2393 m ν t))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_5791_1_2393 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)))))) :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_5791_1_2393 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_5791_1_1418 p) (ec83087_5791_1_1316 p) (ec83087_5791_1_1375 p)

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
private theorem ec83087_5791_1_2612 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_344 (ec83087_5791_1_2407 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2617 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_409 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2619 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_344 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2620 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_409 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2622 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 48357032784585166988247302148) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 48357032784585166988247302148) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 48357032784585166988247302148) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2623 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 115327369472) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 115327369472) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 115327369472) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2624 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) ec83087_5791_1_409 (ec83087_5791_1_2401 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2625 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2631 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2645 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2651 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2610 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2671 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2610 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2675 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2618 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2883 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2885 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2889 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) ec83087_5791_1_280 ec83087_5791_1_679 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2618 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_679) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2675 p ec83087_5791_1_280 ec83087_5791_1_679

omit fit hP hm hL in
private theorem ec83087_5791_1_2890 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2891 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) ec83087_5791_1_280 ec83087_5791_1_590 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2610 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_590) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2610 p) ec83087_5791_1_280 ec83087_5791_1_590

omit fit hP hm hL in
private theorem ec83087_5791_1_2909 :
    ∀ (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2888 m ν t) (Nat.add k l) Bool.true :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2888 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_2918 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_637 (ec83087_5791_1_2768 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2919 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_637 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2921 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_554 (ec83087_5791_1_2759 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2922 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) d t :=
  fun (m : Nat) ↦ ec83087_5791_1_911 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2923 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_918 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2927 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2928 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2931 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 179753369602640) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 179753369602640) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 179753369602640) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_637 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2932 :
    ∀ (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  fun (m : Nat) ↦ ec83087_5791_1_849 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2934 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17763960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17763960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17763960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2935 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_543 (ec83087_5791_1_2774 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_909 (ec83087_5791_1_2774 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2938 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2916 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2939 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2943 :
    ∀ (m k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) (Nat.add k l) (Bool.or s t) :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2936 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_2944 :
    ∀ (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2936 m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2936 m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2936 m) (Nat.add k l) Bool.false :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2936 m)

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
private theorem ec83087_5791_1_2954 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2960 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2961 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2916 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2962 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_2965 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2929 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2929 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3011 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_562 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3012 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_666 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3013 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_392 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_634 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3015 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_606 (ec83087_5791_1_2870 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3018 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3022 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3033 :
    ∀ (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3010 m t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add k l) Bool.false :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3010 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3048 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_651 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3049 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) ec83087_5791_1_651 (ec83087_5791_1_2877 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7253555139048703932751046246412) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7253555139048703932751046246412) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7253555139048703932751046246412) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_651 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3068 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3046 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3046 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3046 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3046 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3108 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 ec83087_5791_1_243 ec83087_5791_1_1284 :=
  ec83087_5791_1_1748 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747

omit fit hP hm hL in
private theorem ec83087_5791_1_3296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3046 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) ec83087_5791_1_735 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3046 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280)) (Nat.mul n ec83087_5791_1_735) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3046 p) ec83087_5791_1_280 ec83087_5791_1_735

omit fit hP hm hL in
private theorem ec83087_5791_1_3305 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_122 ec83087_5791_1_762 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849

omit fit hP hm hL in
private theorem ec83087_5791_1_3310 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_766 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842

omit fit hP hm hL in
private theorem ec83087_5791_1_3351 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_543 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_849 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3352 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) d t_1 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_911 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3353 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_909 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3354 :
    ∀ (m : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_543 d) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_918 (ec83087_5791_1_3203 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3360 :
    ∀ (m : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add k l) (Bool.or s t_1) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3356 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3366 :
    ∀ (m : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3356 m t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3356 m t) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add k l) Bool.false :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_3356 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_5791_1_166) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_968 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1242 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_5791_1_969 p).1 (ec83087_5791_1_2047 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_5791_1_1242 p) (ec83087_5791_1_145 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_3697 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_404 ec83087_5791_1_1545 :=
  ec83087_5791_1_2083 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068

omit fit hP hm hL in
private theorem ec83087_5791_1_3759 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1256 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_158 p) (ec83087_5791_1_3415 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3760 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_171 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1256 p) (ec83087_5791_1_171 p) (ec83087_5791_1_3415 p) (ec83087_5791_1_158 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3764 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_188 ec83087_5791_1_1660 :=
  ec83087_5791_1_2157 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128

omit fit hP hm hL in
private theorem ec83087_5791_1_3767 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) ec83087_5791_1_194 (ec83087_5791_1_1658 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2166 p ec83087_5791_1_194 (ec83087_5791_1_157 p) (ec83087_5791_1_1658 p) (ec83087_5791_1_2163 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3772 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) ec83087_5791_1_198 (ec83087_5791_1_1661 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2154 p ec83087_5791_1_198 (ec83087_5791_1_152 p) (ec83087_5791_1_1661 p) (ec83087_5791_1_2129 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3773 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) ec83087_5791_1_213 (ec83087_5791_1_1278 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2111 p ec83087_5791_1_213 (ec83087_5791_1_1308 p) (ec83087_5791_1_1278 p) (ec83087_5791_1_2125 p)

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
private theorem ec83087_5791_1_3811 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) d t_1 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3813 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3814 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3815 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k l : Nat) (s t_1 : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) l t_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.add k l) (Bool.or s t_1) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_3809 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3816 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_3809 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3820 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3809 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3821 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3809 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3822 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3809 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_3872 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) ec83087_5791_1_182 (ec83087_5791_1_1755 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2256 p ec83087_5791_1_182 (ec83087_5791_1_363 p) (ec83087_5791_1_1755 p) (ec83087_5791_1_2276 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_251 (ec83087_5791_1_1750 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_251 (ec83087_5791_1_410 p) (ec83087_5791_1_1750 p) (ec83087_5791_1_2253 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_168 (ec83087_5791_1_1743 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2260 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_3908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) ec83087_5791_1_280 ec83087_5791_1_868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3822 p m ν t ec83087_5791_1_280 ec83087_5791_1_868

omit fit hP hm hL in
private theorem ec83087_5791_1_4014 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 ec83087_5791_1_2310 ec83087_5791_1_207 ec83087_5791_1_1280 :=
  ec83087_5791_1_2531 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529

omit fit hP hm hL in
private theorem ec83087_5791_1_4042 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_5791_1_336 (ec83087_5791_1_2380 p) ec83087_5791_1_207 (ec83087_5791_1_1327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2596 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4053 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_214 (ec83087_5791_1_1696 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2623 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) ec83087_5791_1_177 (ec83087_5791_1_1702 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2622 p ec83087_5791_1_177 (ec83087_5791_1_1381 p) (ec83087_5791_1_1702 p) (ec83087_5791_1_2624 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4106 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) ec83087_5791_1_124 ec83087_5791_1_808 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2111 p ec83087_5791_1_124 (ec83087_5791_1_157 p) ec83087_5791_1_808 (ec83087_5791_1_3773 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4111 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838 ec83087_5791_1_195 ec83087_5791_1_1281 :=
  ec83087_5791_1_2083 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697

omit fit hP hm hL in
private theorem ec83087_5791_1_4184 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) ec83087_5791_1_132 ec83087_5791_1_900 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2166 p ec83087_5791_1_132 (ec83087_5791_1_1304 p) ec83087_5791_1_900 (ec83087_5791_1_3767 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4186 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 ec83087_5791_1_80 ec83087_5791_1_862 :=
  ec83087_5791_1_2157 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764

omit fit hP hm hL in
private theorem ec83087_5791_1_4187 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 ec83087_5791_1_111 ec83087_5791_1_744 :=
  ec83087_5791_1_2123 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774

omit fit hP hm hL in
private theorem ec83087_5791_1_4191 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) ec83087_5791_1_78 ec83087_5791_1_772 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2154 p ec83087_5791_1_78 (ec83087_5791_1_1299 p) ec83087_5791_1_772 (ec83087_5791_1_3772 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4193 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1430 p).1 (ec83087_5791_1_3760 p) ((ec83087_5791_1_965 p).1 (ec83087_5791_1_2047 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_4254 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_70 ec83087_5791_1_776 :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_70 (ec83087_5791_1_2462 m ν t) ec83087_5791_1_776 (ec83087_5791_1_2883 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_388 (ec83087_5791_1_2063 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4270 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_417 (ec83087_5791_1_2484 m) :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_319 ec83087_5791_1_2018 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) ec83087_5791_1_38 ec83087_5791_1_845 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2260 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) ec83087_5791_1_71 ec83087_5791_1_855 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2256 p ec83087_5791_1_71 (ec83087_5791_1_1381 p) ec83087_5791_1_855 (ec83087_5791_1_3872 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7346224) ec83087_5791_1_349 (ec83087_5791_1_2053 p) ec83087_5791_1_17 ec83087_5791_1_774 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2271 p ec83087_5791_1_17 (ec83087_5791_1_1379 p) ec83087_5791_1_774 (ec83087_5791_1_3875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_171 p) (ec83087_5791_1_1269 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_171 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_5791_1_1269 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_5791_1_1480 p).2.2.2.2.2.2.1 (ec83087_5791_1_4193 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4329 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_172 ec83087_5791_1_1728 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3012 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) ec83087_5791_1_327 (ec83087_5791_1_2264 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3043 p ec83087_5791_1_327 (ec83087_5791_1_1308 p) (ec83087_5791_1_2264 p) (ec83087_5791_1_3049 p)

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
private theorem ec83087_5791_1_4396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) ec83087_5791_1_115 ec83087_5791_1_872 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2623 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) ec83087_5791_1_94 ec83087_5791_1_914 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2622 p ec83087_5791_1_94 (ec83087_5791_1_1315 p) ec83087_5791_1_914 (ec83087_5791_1_4056 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4448 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_417 (ec83087_5791_1_2969 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4466 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_5791_1_638 ec83087_5791_1_1838) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_638 (nat_lit 1)) :=
  ec83087_5791_1_2064 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_5791_1_4353

omit fit hP hm hL in
private theorem ec83087_5791_1_4541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_185 ec83087_5791_1_1384 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4549 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_409 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2617 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166988247302148)) (ec83087_5791_1_4399 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4550 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_344 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2619 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec83087_5791_1_4396 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_170 ec83087_5791_1_1385 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4573 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec83087_5791_1_392 (ec83087_5791_1_2870 m t) ec83087_5791_1_72 ec83087_5791_1_1016 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3012 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4582 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_212 ec83087_5791_1_1633 :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4608 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) ec83087_5791_1_209 (ec83087_5791_1_1322 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3043 p ec83087_5791_1_209 (ec83087_5791_1_1601 p) (ec83087_5791_1_1322 p) (ec83087_5791_1_4330 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4628 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_326 (ec83087_5791_1_3201 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3812 p m ν t ec83087_5791_1_326 (ec83087_5791_1_1601 p) (ec83087_5791_1_3201 m ν t) (ec83087_5791_1_3813 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4672 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) ec83087_5791_1_101 ec83087_5791_1_745 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2927 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4679 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) ec83087_5791_1_136 ec83087_5791_1_860 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2934 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4697 :
    ∀ (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_2774 m) ec83087_5791_1_85 ec83087_5791_1_897 :=
  fun (m : Nat) ↦ ec83087_5791_1_2922 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)

omit fit hP hm hL in
private theorem ec83087_5791_1_4718 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_212 (ec83087_5791_1_1885 m) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4719 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) ec83087_5791_1_119 ec83087_5791_1_799 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3043 p ec83087_5791_1_119 (ec83087_5791_1_362 p) ec83087_5791_1_799 (ec83087_5791_1_4608 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4743 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_637 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2931 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 179753369602640)) (ec83087_5791_1_4672 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4744 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_554 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2930 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17763960)) (ec83087_5791_1_4679 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4781 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_651 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3056 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253555139048703932751046246412)) (ec83087_5791_1_4719 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_4822 :
    ∀ (m : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_5791_1_543 (ec83087_5791_1_3203 m t) ec83087_5791_1_85 ec83087_5791_1_897 :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3352 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4834 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_211 ec83087_5791_1_1671 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3812 p m ν t ec83087_5791_1_211 (ec83087_5791_1_2462 m ν t) ec83087_5791_1_1671 (ec83087_5791_1_4628 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4899 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_109 ec83087_5791_1_853 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3812 p m ν t ec83087_5791_1_109 ec83087_5791_1_1289 ec83087_5791_1_853 (ec83087_5791_1_4834 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4927 :
    @LT.lt Real Real.instLT ec83087_5791_1_1324 ec83087_5791_1_461 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_5791_1_249 ec83087_5791_1_1677 (Nat.add ec83087_5791_1_875 ec83087_5791_1_690) ec83087_5791_1_1324 ec83087_5791_1_461 (Nat.mul (nat_lit 10) ec83087_5791_1_618) (Nat.mul (nat_lit 7) ec83087_5791_1_414) (ec83087_5791_1_1871 ec83087_5791_1_1289 ec83087_5791_1_618 (nat_lit 10) (ec83087_5791_1_1848 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1859 ec83087_5791_1_280 ec83087_5791_1_414 (nat_lit 7) (ec83087_5791_1_1834 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1841 ec83087_5791_1_1359 ec83087_5791_1_518 ec83087_5791_1_875 ec83087_5791_1_690 (ec83087_5791_1_1859 ec83087_5791_1_1289 ec83087_5791_1_545 (nat_lit 100) (ec83087_5791_1_1834 ec83087_5791_1_60 ec83087_5791_1_1289 ec83087_5791_1_766 ec83087_5791_1_1842)) (ec83087_5791_1_1871 ec83087_5791_1_280 ec83087_5791_1_397 (nat_lit 70) (ec83087_5791_1_1848 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_5791_1_3310)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2)

omit fit hP hm hL in
private theorem ec83087_5791_1_4964 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3811 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72535551390487039327510462464280)) (ec83087_5791_1_4899 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_4989 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 676) ec83087_5791_1_187 ec83087_5791_1_1685 (Nat.add ec83087_5791_1_962 ec83087_5791_1_1294) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 (nat_lit 0) (ec83087_5791_1_296 ec83087_5791_1_122) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_5791_1_1852) (ec83087_5791_1_1844 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849) (nat_lit 99) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1852 ec83087_5791_1_962 ec83087_5791_1_1294 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_1852 ec83087_5791_1_550 Bool.false (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_1852 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_377 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_5791_1_1852) (ec83087_5791_1_1850 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_5791_1_3305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1852 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_628 ec83087_5791_1_759 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_5791_1_1852 ec83087_5791_1_280 ec83087_5791_1_318 (nat_lit 69) (ec83087_5791_1_1844 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676)) ec83087_5791_1_3305)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_5791_1_1852 ec83087_5791_1_1289 ec83087_5791_1_565 (nat_lit 100) (ec83087_5791_1_1850 ec83087_5791_1_122 ec83087_5791_1_1289 ec83087_5791_1_762 ec83087_5791_1_1849)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1))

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
private theorem ec83087_5791_1_5398 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2066 (Nat.add ec83087_5791_1_1607 ec83087_5791_1_2830) (Bool.or Bool.true Bool.true) :=
  ec83087_5791_1_2102 ec83087_5791_1_1607 ec83087_5791_1_2830 Bool.true Bool.true (ec83087_5791_1_2098 ec83087_5791_1_1541 Bool.true (nat_lit 12799) (ec83087_5791_1_2099 ec83087_5791_1_511 ec83087_5791_1_276 ec83087_5791_1_1032 ec83087_5791_1_1213 (ec83087_5791_1_2506 (nat_lit 69) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_146 ec83087_5791_1_1160 (nat_lit 100) (ec83087_5791_1_2079 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_5791_1_366 ec83087_5791_1_1927 (Nat.add ec83087_5791_1_1408 ec83087_5791_1_1492) ec83087_5791_1_511 ec83087_5791_1_276 (Nat.mul (nat_lit 69) ec83087_5791_1_537) (Nat.mul (nat_lit 100) ec83087_5791_1_1004) (ec83087_5791_1_2181 ec83087_5791_1_280 ec83087_5791_1_537 (nat_lit 69) (ec83087_5791_1_2110 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2175 ec83087_5791_1_146 ec83087_5791_1_1004 (nat_lit 100) (ec83087_5791_1_2165 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2109 ec83087_5791_1_1408 ec83087_5791_1_1492 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2109 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_791 ec83087_5791_1_1045 (ec83087_5791_1_2175 ec83087_5791_1_280 ec83087_5791_1_678 (nat_lit 69) (ec83087_5791_1_2165 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_5791_1_4186)) (ec83087_5791_1_2181 ec83087_5791_1_1289 ec83087_5791_1_907 (nat_lit 100) (ec83087_5791_1_2110 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2109 ec83087_5791_1_1390 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2109 ec83087_5791_1_1289 ec83087_5791_1_146 ec83087_5791_1_916 ec83087_5791_1_1056 (ec83087_5791_1_2165 ec83087_5791_1_80 ec83087_5791_1_1289 ec83087_5791_1_862 ec83087_5791_1_3764) (ec83087_5791_1_2110 ec83087_5791_1_188 ec83087_5791_1_146 ec83087_5791_1_1660 ec83087_5791_1_2128) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_5791_1_2102 ec83087_5791_1_1651 ec83087_5791_1_2012 Bool.true Bool.false (ec83087_5791_1_2098 ec83087_5791_1_1598 Bool.true (nat_lit 99) (ec83087_5791_1_2099 ec83087_5791_1_430 ec83087_5791_1_278 ec83087_5791_1_992 ec83087_5791_1_1247 (ec83087_5791_1_2506 (nat_lit 20493) ec83087_5791_1_4466) (ec83087_5791_1_2101 ec83087_5791_1_155 ec83087_5791_1_1230 (nat_lit 1280) (ec83087_5791_1_2079 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_5791_1_335 ec83087_5791_1_1561 (Nat.add ec83087_5791_1_1495 ec83087_5791_1_1530) ec83087_5791_1_430 ec83087_5791_1_278 (Nat.mul (nat_lit 20493) ec83087_5791_1_631) (Nat.mul (nat_lit 1280) ec83087_5791_1_979) (ec83087_5791_1_1758 ec83087_5791_1_280 ec83087_5791_1_631 (nat_lit 20493) (ec83087_5791_1_1746 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1775 ec83087_5791_1_155 ec83087_5791_1_979 (nat_lit 1280) (ec83087_5791_1_1752 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_1744 ec83087_5791_1_1495 ec83087_5791_1_1530 Bool.true Bool.false (ec83087_5791_1_1760 ec83087_5791_1_1403 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_1744 ec83087_5791_1_430 ec83087_5791_1_258 ec83087_5791_1_874 ec83087_5791_1_1087 (ec83087_5791_1_1775 ec83087_5791_1_280 ec83087_5791_1_676 (nat_lit 20493) (ec83087_5791_1_1752 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_5791_1_3807)) (ec83087_5791_1_1758 ec83087_5791_1_153 ec83087_5791_1_787 (nat_lit 12800) (ec83087_5791_1_1746 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_5791_1_426 ec83087_5791_1_1915 (Nat.add ec83087_5791_1_1490 ec83087_5791_1_1575) ec83087_5791_1_430 ec83087_5791_1_258 (Nat.mul (nat_lit 20493) ec83087_5791_1_588) (Nat.mul (nat_lit 12800) ec83087_5791_1_971) (ec83087_5791_1_2170 ec83087_5791_1_280 ec83087_5791_1_588 (nat_lit 20493) (ec83087_5791_1_2105 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2172 ec83087_5791_1_153 ec83087_5791_1_971 (nat_lit 12800) (ec83087_5791_1_2152 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_5791_1_2140 ec83087_5791_1_1490 ec83087_5791_1_1575 Bool.true Bool.false (ec83087_5791_1_2174 ec83087_5791_1_1429 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_5791_1_2140 ec83087_5791_1_511 ec83087_5791_1_1359 ec83087_5791_1_789 ec83087_5791_1_978 (ec83087_5791_1_2172 ec83087_5791_1_280 ec83087_5791_1_643 (nat_lit 69) (ec83087_5791_1_2152 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_5791_1_4187)) (ec83087_5791_1_2170 ec83087_5791_1_1289 ec83087_5791_1_857 (nat_lit 100) (ec83087_5791_1_2105 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_5791_1_2174 ec83087_5791_1_1509 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_5791_1_2140 ec83087_5791_1_1339 ec83087_5791_1_256 ec83087_5791_1_1007 ec83087_5791_1_1176 (ec83087_5791_1_2172 ec83087_5791_1_1289 ec83087_5791_1_831 (nat_lit 594) (ec83087_5791_1_2152 ec83087_5791_1_111 ec83087_5791_1_1289 ec83087_5791_1_744 ec83087_5791_1_3774)) (ec83087_5791_1_2170 ec83087_5791_1_153 ec83087_5791_1_1096 (nat_lit 256) (ec83087_5791_1_2105 ec83087_5791_1_210 ec83087_5791_1_153 ec83087_5791_1_1675 ec83087_5791_1_2117)) ec83087_5791_1_964)))))) (ec83087_5791_1_1760 ec83087_5791_1_1461 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_1744 ec83087_5791_1_259 ec83087_5791_1_155 ec83087_5791_1_1088 ec83087_5791_1_1059 (ec83087_5791_1_1775 ec83087_5791_1_153 ec83087_5791_1_825 (nat_lit 10) (ec83087_5791_1_1752 ec83087_5791_1_84 ec83087_5791_1_153 ec83087_5791_1_812 ec83087_5791_1_3108)) (ec83087_5791_1_1746 ec83087_5791_1_243 ec83087_5791_1_155 ec83087_5791_1_1284 ec83087_5791_1_1747) ec83087_5791_1_481)))))) (ec83087_5791_1_2098 ec83087_5791_1_1934 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2066 ec83087_5791_1_886 ec83087_5791_1_156 ec83087_5791_1_1621 ec83087_5791_1_1008 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_5791_1_2066 ec83087_5791_1_279 ec83087_5791_1_155 ec83087_5791_1_1205 ec83087_5791_1_1206 (ec83087_5791_1_2096 ec83087_5791_1_146 ec83087_5791_1_1130 (nat_lit 10) (ec83087_5791_1_2064 ec83087_5791_1_195 ec83087_5791_1_146 ec83087_5791_1_1281 ec83087_5791_1_3697)) (ec83087_5791_1_2064 ec83087_5791_1_404 ec83087_5791_1_155 ec83087_5791_1_1545 ec83087_5791_1_2068)) (ec83087_5791_1_2079 ec83087_5791_1_126 ec83087_5791_1_156 ec83087_5791_1_898 ec83087_5791_1_4111) ec83087_5791_1_949)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5422 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3356 m t) (Nat.add ec83087_5791_1_1468 ec83087_5791_1_2355) (Bool.or Bool.false Bool.false) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3360 m t ec83087_5791_1_1468 ec83087_5791_1_2355 Bool.false Bool.false (ec83087_5791_1_3366 m t ec83087_5791_1_453 (ec83087_5791_1_1526 m) ec83087_5791_1_1082 ec83087_5791_1_1053 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3356 m t) ec83087_5791_1_280 ec83087_5791_1_865 (nat_lit 2) (ec83087_5791_1_3354 m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4822 m t))) (ec83087_5791_1_3351 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)) (ec83087_5791_1_801 (ec83087_5791_1_2774 m) ec83087_5791_1_2894 ec83087_5791_1_453 (ec83087_5791_1_1526 m) ec83087_5791_1_1069 ec83087_5791_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_280 ec83087_5791_1_793 (nat_lit 2) (ec83087_5791_1_2932 m (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4697 m))) (ec83087_5791_1_2923 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_5791_1_2943 m ec83087_5791_1_1468 ec83087_5791_1_2355 Bool.false Bool.false (ec83087_5791_1_2944 m ec83087_5791_1_453 ec83087_5791_1_1270 ec83087_5791_1_1082 ec83087_5791_1_1053 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_280 ec83087_5791_1_865 (nat_lit 2) (ec83087_5791_1_2923 m (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4697 m))) (ec83087_5791_1_2932 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 ec83087_5791_1_1270 ec83087_5791_1_453 ec83087_5791_1_1546)) (ec83087_5791_1_2943 m ec83087_5791_1_1251 ec83087_5791_1_1913 Bool.false Bool.false (ec83087_5791_1_2944 m OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_144 m) (nat_lit 0) ec83087_5791_1_1192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2936 m)) (ec83087_5791_1_2932 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2936 m) (ec83087_5791_1_1380 m) (ec83087_5791_1_1526 m) ec83087_5791_1_1563 ec83087_5791_1_1167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_2936 m) ec83087_5791_1_1270 (ec83087_5791_1_144 m) ec83087_5791_1_1092 ec83087_5791_1_1198 (ec83087_5791_1_2923 m ec83087_5791_1_85 ec83087_5791_1_1270 ec83087_5791_1_897 (ec83087_5791_1_4582 m)) (ec83087_5791_1_2923 m ec83087_5791_1_417 (ec83087_5791_1_144 m) (ec83087_5791_1_2484 m) (ec83087_5791_1_2935 m))) (ec83087_5791_1_2932 m ec83087_5791_1_212 (ec83087_5791_1_1526 m) ec83087_5791_1_1633 (ec83087_5791_1_4270 m)) (ec83087_5791_1_1387 m)))))) (ec83087_5791_1_3360 m t ec83087_5791_1_1251 ec83087_5791_1_1913 Bool.false Bool.false (ec83087_5791_1_3366 m t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_457 t) (nat_lit 0) ec83087_5791_1_1192 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_3356 m t)) (ec83087_5791_1_3351 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t)) (ec83087_5791_1_312 t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3356 m t) (ec83087_5791_1_1727 m t) (ec83087_5791_1_1876 m t) ec83087_5791_1_1563 ec83087_5791_1_1167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3356 m t) (ec83087_5791_1_1526 m) (ec83087_5791_1_457 t) ec83087_5791_1_1092 ec83087_5791_1_1198 (ec83087_5791_1_3354 m t ec83087_5791_1_85 (ec83087_5791_1_1526 m) ec83087_5791_1_897 (ec83087_5791_1_4718 m t)) (ec83087_5791_1_3354 m t ec83087_5791_1_417 (ec83087_5791_1_457 t) (ec83087_5791_1_2969 m t) (ec83087_5791_1_3353 m t))) (ec83087_5791_1_3351 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)) (ec83087_5791_1_1709 m t)))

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
private theorem ec83087_5791_1_5486 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE ec83087_5791_1_453 (ec83087_5791_1_1876 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_801 (ec83087_5791_1_3203 m t) ec83087_5791_1_2894 ec83087_5791_1_453 (ec83087_5791_1_1876 m t) ec83087_5791_1_1069 ec83087_5791_1_1172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3356 m t) ec83087_5791_1_280 ec83087_5791_1_793 (nat_lit 2) (ec83087_5791_1_3351 m t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) (ec83087_5791_1_4822 m t))) (ec83087_5791_1_3354 m t ec83087_5791_1_212 (ec83087_5791_1_1876 m t) (ec83087_5791_1_1885 m) (ec83087_5791_1_4448 m t)) (nat_lit 0) ((by decide +kernel)) Bool.false (ec83087_5791_1_5422 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5487 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 1) ec83087_5791_1_280) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec83087_5791_1_1876 m t)) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_147 (nat_lit 1) (nat_lit 0) ec83087_5791_1_280 (ec83087_5791_1_1876 m t) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842 (ec83087_5791_1_5486 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5511 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_5791_1_2530 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) (Bool.or Bool.true Bool.false) :=
  ec83087_5791_1_5455 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_5791_1_2530 ec83087_5791_1_1396 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_5791_1_2530 ec83087_5791_1_156 ec83087_5791_1_1693 ec83087_5791_1_822 ec83087_5791_1_1067 (ec83087_5791_1_2527 ec83087_5791_1_1 ec83087_5791_1_156 ec83087_5791_1_798 ec83087_5791_1_4014) (ec83087_5791_1_2526 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529) ec83087_5791_1_2424))

omit fit hP hm hL in
private theorem ec83087_5791_1_5528 :
    @LT.lt Real Real.instLT ec83087_5791_1_458 ec83087_5791_1_1749 :=
  ec83087_5791_1_701 ec83087_5791_1_2310 (Nat.add ec83087_5791_1_1409 ec83087_5791_1_1489) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_1064) (ec83087_5791_1_2540 ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2526 (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_5791_1_4337)) (ec83087_5791_1_2561 ec83087_5791_1_1693 ec83087_5791_1_1064 (nat_lit 256) (ec83087_5791_1_2527 ec83087_5791_1_207 ec83087_5791_1_1693 ec83087_5791_1_1280 ec83087_5791_1_2529)) (nat_lit 0) ((by decide +kernel)) ec83087_5791_1_5511

omit fit hP hm hL in
private theorem ec83087_5791_1_5543 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_1337 ec83087_5791_1_1000) Bool.false :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3033 m t (ec83087_5791_1_563 ec83087_5791_1_1365) (ec83087_5791_1_1889 m t) ec83087_5791_1_1337 ec83087_5791_1_1000 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3010 m t) ec83087_5791_1_465 ec83087_5791_1_1365 ec83087_5791_1_609 ec83087_5791_1_1040 (ec83087_5791_1_3011 m t (nat_lit 1) ec83087_5791_1_465 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4573 m t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_3010 m t) ec83087_5791_1_1289 ec83087_5791_1_937 (nat_lit 1) (ec83087_5791_1_3011 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)))) (ec83087_5791_1_3013 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)) (ec83087_5791_1_5487 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5551 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_861 ec83087_5791_1_1169) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_458 ec83087_5791_1_1749 ec83087_5791_1_861 ec83087_5791_1_1169 (ec83087_5791_1_2609 p ec83087_5791_1_280 ec83087_5791_1_680 (nat_lit 5865) (ec83087_5791_1_2591 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2605 p ec83087_5791_1_1693 ec83087_5791_1_1067 (nat_lit 256) (ec83087_5791_1_2582 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p))) ec83087_5791_1_5528

omit fit hP hm hL in
private theorem ec83087_5791_1_5563 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) ec83087_5791_1_1486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1442 ec83087_5791_1_1486 Bool.true Bool.false (ec83087_5791_1_5551 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5593 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_975 ec83087_5791_1_1662) (Bool.or Bool.true Bool.false) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3018 m t ec83087_5791_1_975 ec83087_5791_1_1662 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_3010 m t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1289 (nat_lit 0) ec83087_5791_1_797 (ec83087_5791_1_3022 m t) (ec83087_5791_1_3013 m t ec83087_5791_1_72 ec83087_5791_1_1289 ec83087_5791_1_1016 (ec83087_5791_1_4329 m t)) ec83087_5791_1_4989) (ec83087_5791_1_5543 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5615 :
    ∀ (m : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3010 m t) (Nat.add ec83087_5791_1_781 ec83087_5791_1_2001) (Bool.or Bool.false Bool.true) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_3018 m t ec83087_5791_1_781 ec83087_5791_1_2001 Bool.false Bool.true (ec83087_5791_1_3033 m t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_465 (nat_lit 0) ec83087_5791_1_603 (ec83087_5791_1_3022 m t) (ec83087_5791_1_3013 m t (nat_lit 1) ec83087_5791_1_465 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec83087_5791_1_4573 m t)) ec83087_5791_1_946) (ec83087_5791_1_5593 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5616 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2599 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5563 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1399 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2599 p) ec83087_5791_1_1693 (ec83087_5791_1_410 p) ec83087_5791_1_1064 ec83087_5791_1_760 (ec83087_5791_1_2591 p ec83087_5791_1_207 ec83087_5791_1_1693 (ec83087_5791_1_1327 p) (ec83087_5791_1_2577 p)) (ec83087_5791_1_2582 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p)) (ec83087_5791_1_5138 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5637 :
    ∀ (m : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) :=
  fun (m : Nat) (t : Int) ↦ ec83087_5791_1_668 (ec83087_5791_1_2870 m t) (ec83087_5791_1_958 ec83087_5791_1_2001) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) (nat_lit 0) ec83087_5791_1_1024 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_3010 m t)) (ec83087_5791_1_3011 m t ec83087_5791_1_172 (ec83087_5791_1_1889 m t) ec83087_5791_1_1728 (ec83087_5791_1_3015 m t)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5615 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5638 :
    ∀ (m : Nat) (t : Int), @LE.le Real Real.instLE OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) :=
  fun (m : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1889 m t) (ec83087_5791_1_5637 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5642 :
    ∀ (m ν : Nat) (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_154 ν) (ec83087_5791_1_1889 m t)) :=
  fun (m ν : Nat) (t : Int) ↦ (ec83087_5791_1_2071 m ν t).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 ν).1 (ec83087_5791_1_5638 m t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5644 :
    ∀ (m ν : Nat) (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_5791_1_144 m) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) :=
  fun (m ν : Nat) (t : Int) ↦ (ec83087_5791_1_2348 m ν t).1 (ec83087_5791_1_5642 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5646 :
    ∀ (m ν : Nat) (t : Int), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_5791_1_2168 m ν t) (ec83087_5791_1_144 m)) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_5644 m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules_q842 m).1

omit fit hP hm hL in
private theorem ec83087_5791_1_5655 :
    ∀ (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_2393 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec83087_5791_1_2462 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_2393 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_2393 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eq (ec83087_5791_1_2462 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_5791_1_2441 m ν t).1 (ec83087_5791_1_5646 m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_5657 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_458 (ec83087_5791_1_633 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_701 (ec83087_5791_1_2380 p) (Nat.add ec83087_5791_1_1442 ec83087_5791_1_1486) ec83087_5791_1_458 (ec83087_5791_1_633 p) ec83087_5791_1_784 (Nat.mul (nat_lit 256) ec83087_5791_1_822) (ec83087_5791_1_2605 p ec83087_5791_1_280 ec83087_5791_1_650 (nat_lit 5865) (ec83087_5791_1_2582 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_5791_1_4370 p))) (ec83087_5791_1_2609 p (ec83087_5791_1_410 p) ec83087_5791_1_822 (nat_lit 256) (ec83087_5791_1_2591 p ec83087_5791_1_1 (ec83087_5791_1_410 p) ec83087_5791_1_798 (ec83087_5791_1_4042 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5616 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5662 :
    ∀ (m ν : Nat) (t : Int), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_2462 m ν t) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_2393 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero → False :=
  fun (m ν : Nat) (t : Int) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revEq_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_2393 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec83087_5791_1_2462 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_5655 m ν t)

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
private theorem ec83087_5791_1_5776 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_908 ec83087_5791_1_1123) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2645 p ec83087_5791_1_504 (ec83087_5791_1_1435 p) ec83087_5791_1_908 ec83087_5791_1_1123 (ec83087_5791_1_2631 p ec83087_5791_1_280 ec83087_5791_1_560 (nat_lit 439875) (ec83087_5791_1_2612 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 115327369472)) (ec83087_5791_1_4396 p))) (ec83087_5791_1_2675 p (ec83087_5791_1_1379 p) ec83087_5791_1_1054 (nat_lit 64) (ec83087_5791_1_2619 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p))) (ec83087_5791_1_5745 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5779 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_1469) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2625 p ec83087_5791_1_1469 Bool.true (nat_lit 65535) (ec83087_5791_1_5776 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5790 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) ec83087_5791_1_1785 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2618 p) ec83087_5791_1_1522 ec83087_5791_1_1785 Bool.true Bool.true (ec83087_5791_1_5779 p)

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
private theorem ec83087_5791_1_5852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2618 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5790 p (ec83087_5791_1_2625 p ec83087_5791_1_1736 Bool.true (nat_lit 63) (ec83087_5791_1_2645 p (ec83087_5791_1_1434 p) (ec83087_5791_1_1535 p) ec83087_5791_1_1126 ec83087_5791_1_1336 (ec83087_5791_1_2631 p (ec83087_5791_1_1379 p) ec83087_5791_1_1030 (nat_lit 65536) (ec83087_5791_1_2612 p ec83087_5791_1_214 (ec83087_5791_1_1379 p) (ec83087_5791_1_1696 p) (ec83087_5791_1_2616 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2618 p) (ec83087_5791_1_1316 p) ec83087_5791_1_451 ec83087_5791_1_927 ec83087_5791_1_768 (ec83087_5791_1_2619 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)) (ec83087_5791_1_2889 p (nat_lit 1048576) (ec83087_5791_1_4550 p))) (ec83087_5791_1_1703 p)))

omit fit hP hm hL in
private theorem ec83087_5791_1_5875 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 115327369472) ec83087_5791_1_344 (ec83087_5791_1_2407 p) (Nat.add ec83087_5791_1_1522 ec83087_5791_1_1785) ec83087_5791_1_514 (ec83087_5791_1_1316 p) (Nat.mul (nat_lit 449383424) ec83087_5791_1_679) (ec83087_5791_1_470 ec83087_5791_1_115) (ec83087_5791_1_2889 p (nat_lit 449383424) (ec83087_5791_1_4550 p)) (ec83087_5791_1_2612 p ec83087_5791_1_115 (ec83087_5791_1_1316 p) ec83087_5791_1_872 (ec83087_5791_1_4053 p)) (nat_lit 63) ((by decide +kernel)) (ec83087_5791_1_5852 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5876 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) → @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_622 (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) (ec83087_5791_1_5875 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5880 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5876 p (ec83087_5791_1_2480 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5881 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_622 (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) (ec83087_5791_1_5880 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5882 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_514 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5881 p (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5906 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_885 ec83087_5791_1_1081) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_514 (ec83087_5791_1_363 p) ec83087_5791_1_885 ec83087_5791_1_1081 (ec83087_5791_1_2289 p ec83087_5791_1_280 ec83087_5791_1_656 (nat_lit 449383424) (ec83087_5791_1_2288 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17975337000004)) (ec83087_5791_1_4288 p))) (ec83087_5791_1_2250 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p)) (ec83087_5791_1_5882 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5907 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.mul (Nat.succ (nat_lit 9999)) ec83087_5791_1_1413) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_1413 Bool.true (nat_lit 9999) (ec83087_5791_1_5906 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5908 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) ec83087_5791_1_1447 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_1483 ec83087_5791_1_1447 Bool.true Bool.false (ec83087_5791_1_5907 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5930 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2282 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5908 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2282 p) (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_1177 ec83087_5791_1_834 (ec83087_5791_1_2289 p (ec83087_5791_1_363 p) ec83087_5791_1_980 (nat_lit 10000) (ec83087_5791_1_2288 p ec83087_5791_1_168 (ec83087_5791_1_363 p) (ec83087_5791_1_1743 p) (ec83087_5791_1_2251 p))) (ec83087_5791_1_2250 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)) (ec83087_5791_1_1189 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_5940 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2916 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2961 p ec83087_5791_1_2065 ec83087_5791_1_1996 Bool.true Bool.true (ec83087_5791_1_2961 p ec83087_5791_1_1235 ec83087_5791_1_1653 Bool.false Bool.true (ec83087_5791_1_2945 p ec83087_5791_1_1154 Bool.false (nat_lit 639) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1100 (nat_lit 0) (ec83087_5791_1_2928 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2916 p)) ec83087_5791_1_956)) (ec83087_5791_1_2945 p ec83087_5791_1_1599 Bool.true (nat_lit 4095) (ec83087_5791_1_2951 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1245 ec83087_5791_1_991 (ec83087_5791_1_2938 p ec83087_5791_1_1289 ec83087_5791_1_1218 (nat_lit 10) (ec83087_5791_1_2928 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p))) (ec83087_5791_1_2947 p ec83087_5791_1_280 ec83087_5791_1_780 (nat_lit 7) (ec83087_5791_1_4744 p)) ec83087_5791_1_4927))) (ec83087_5791_1_5838 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5949 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_494 (ec83087_5791_1_1381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17975337000004) ec83087_5791_1_353 (ec83087_5791_1_2051 p) (Nat.add ec83087_5791_1_1483 ec83087_5791_1_1447) ec83087_5791_1_494 (ec83087_5791_1_1381 p) (Nat.mul (nat_lit 4493834240000) ec83087_5791_1_539) (ec83087_5791_1_449 ec83087_5791_1_38) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2282 p) ec83087_5791_1_280 ec83087_5791_1_539 (nat_lit 4493834240000) (ec83087_5791_1_2250 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17975337000004)) (ec83087_5791_1_4288 p))) (ec83087_5791_1_2288 p ec83087_5791_1_38 (ec83087_5791_1_1381 p) ec83087_5791_1_845 (ec83087_5791_1_3876 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_5930 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5983 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_997 ec83087_5791_1_1234) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2965 p ec83087_5791_1_494 (ec83087_5791_1_1381 p) ec83087_5791_1_997 ec83087_5791_1_1234 (ec83087_5791_1_2960 p ec83087_5791_1_280 ec83087_5791_1_852 (nat_lit 4493834240000) (ec83087_5791_1_2919 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 179753369602640)) (ec83087_5791_1_4672 p))) (ec83087_5791_1_2931 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)) (ec83087_5791_1_5949 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5991 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1564) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2954 p ec83087_5791_1_1564 Bool.true (nat_lit 9) (ec83087_5791_1_5983 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5995 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) ec83087_5791_1_1185 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_1610 ec83087_5791_1_1185) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2962 p ec83087_5791_1_1610 ec83087_5791_1_1185 Bool.true Bool.true (ec83087_5791_1_5991 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_5999 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1379 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17763960) ec83087_5791_1_554 (ec83087_5791_1_2759 p) (Nat.add ec83087_5791_1_2065 ec83087_5791_1_1996) ec83087_5791_1_1576 (ec83087_5791_1_1379 p) (Nat.add ec83087_5791_1_1044 ec83087_5791_1_1267) (ec83087_5791_1_722 ec83087_5791_1_170) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2916 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1044 ec83087_5791_1_1267 (ec83087_5791_1_2930 p ec83087_5791_1_136 ec83087_5791_1_465 ec83087_5791_1_860 (ec83087_5791_1_4551 p)) (ec83087_5791_1_2947 p ec83087_5791_1_1289 ec83087_5791_1_1201 (nat_lit 64) (ec83087_5791_1_2930 p ec83087_5791_1_388 ec83087_5791_1_1289 (ec83087_5791_1_2063 p) (ec83087_5791_1_2921 p)))) (ec83087_5791_1_2928 p ec83087_5791_1_170 (ec83087_5791_1_1379 p) ec83087_5791_1_1385 (ec83087_5791_1_4268 p)) (nat_lit 639) ((by decide +kernel)) (ec83087_5791_1_5940 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6040 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_1610 ec83087_5791_1_1185) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_5995 p (ec83087_5791_1_2954 p ec83087_5791_1_970 Bool.true (nat_lit 44938342399551) (ec83087_5791_1_2965 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_856 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_2929 p)) (ec83087_5791_1_4743 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842))

omit fit hP hm hL in
private theorem ec83087_5791_1_6060 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1316 p) ec83087_5791_1_534) (ec83087_5791_1_1379 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1316 p) ec83087_5791_1_280 ((ec83087_5791_1_1182 p).1 (ec83087_5791_1_5139 p))) (ec83087_5791_1_5999 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1316 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1316 p) ec83087_5791_1_534 (ec83087_5791_1_6060 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6066 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1316 p) (ec83087_5791_1_1418 p) (ec83087_5791_1_6062 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6070 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1418 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6066 p (ec83087_5791_1_2480 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6073 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1418 p) (ec83087_5791_1_363 p) (ec83087_5791_1_6070 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6074 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_363 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6073 p (ec83087_5791_1_2104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6099 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2275 p) (Nat.add ec83087_5791_1_765 ec83087_5791_1_1051) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2275 p) ec83087_5791_1_534 (ec83087_5791_1_363 p) ec83087_5791_1_765 ec83087_5791_1_1051 (ec83087_5791_1_2291 p ec83087_5791_1_280 ec83087_5791_1_671 (nat_lit 18446744073709551616) (ec83087_5791_1_2286 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064680004)) (ec83087_5791_1_4289 p))) (ec83087_5791_1_2254 p ec83087_5791_1_182 (ec83087_5791_1_363 p) (ec83087_5791_1_1755 p) (ec83087_5791_1_2276 p)) (ec83087_5791_1_6074 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6104 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2275 p) (Nat.mul (Nat.succ (nat_lit 9999)) ec83087_5791_1_1419) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2275 p) ec83087_5791_1_1419 Bool.true (nat_lit 9999) (ec83087_5791_1_6099 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6113 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2275 p) ec83087_5791_1_1445 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2275 p) (Nat.add ec83087_5791_1_1494 ec83087_5791_1_1445) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2275 p) ec83087_5791_1_1494 ec83087_5791_1_1445 Bool.true Bool.false (ec83087_5791_1_6104 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6142 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2275 p) (Nat.add ec83087_5791_1_1494 ec83087_5791_1_1445) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6113 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2275 p) (ec83087_5791_1_605 p) (ec83087_5791_1_1381 p) ec83087_5791_1_1117 ec83087_5791_1_896 (ec83087_5791_1_2291 p (ec83087_5791_1_363 p) ec83087_5791_1_1015 (nat_lit 10000) (ec83087_5791_1_2286 p ec83087_5791_1_182 (ec83087_5791_1_363 p) (ec83087_5791_1_1755 p) (ec83087_5791_1_2276 p))) (ec83087_5791_1_2254 p ec83087_5791_1_71 (ec83087_5791_1_1381 p) ec83087_5791_1_855 (ec83087_5791_1_3872 p)) (ec83087_5791_1_1189 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6160 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_523 (ec83087_5791_1_1381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 737869762948382064680004) ec83087_5791_1_408 (ec83087_5791_1_2052 p) (Nat.add ec83087_5791_1_1494 ec83087_5791_1_1445) ec83087_5791_1_523 (ec83087_5791_1_1381 p) (Nat.mul (nat_lit 184467440737095516160000) ec83087_5791_1_556) (ec83087_5791_1_497 ec83087_5791_1_71) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2275 p) ec83087_5791_1_280 ec83087_5791_1_556 (nat_lit 184467440737095516160000) (ec83087_5791_1_2254 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064680004)) (ec83087_5791_1_4289 p))) (ec83087_5791_1_2286 p ec83087_5791_1_71 (ec83087_5791_1_1381 p) ec83087_5791_1_855 (ec83087_5791_1_3872 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6142 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6167 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2929 p) (Nat.add ec83087_5791_1_2032 ec83087_5791_1_1978) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2962 p ec83087_5791_1_2032 ec83087_5791_1_1978 Bool.true Bool.true (ec83087_5791_1_2962 p ec83087_5791_1_1236 ec83087_5791_1_1612 Bool.false Bool.true (ec83087_5791_1_2954 p ec83087_5791_1_1174 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_2929 p) ec83087_5791_1_465 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_1066 (nat_lit 0) (ec83087_5791_1_2919 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_2929 p)) ec83087_5791_1_956)) (ec83087_5791_1_2954 p ec83087_5791_1_1556 Bool.true (nat_lit 63) (ec83087_5791_1_2965 p ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1210 ec83087_5791_1_1001 (ec83087_5791_1_2960 p ec83087_5791_1_1289 ec83087_5791_1_1146 (nat_lit 10) (ec83087_5791_1_2919 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p))) (ec83087_5791_1_2939 p ec83087_5791_1_280 ec83087_5791_1_856 (nat_lit 7) (ec83087_5791_1_4743 p)) ec83087_5791_1_4927))) (ec83087_5791_1_6040 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6201 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) (Nat.add ec83087_5791_1_814 ec83087_5791_1_974) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_2651 p ec83087_5791_1_523 (ec83087_5791_1_1381 p) ec83087_5791_1_814 ec83087_5791_1_974 (ec83087_5791_1_2671 p ec83087_5791_1_280 ec83087_5791_1_611 (nat_lit 184467440737095516160000) (ec83087_5791_1_2620 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 48357032784585166988247302148)) (ec83087_5791_1_4399 p))) (ec83087_5791_1_2617 p ec83087_5791_1_177 (ec83087_5791_1_1381 p) (ec83087_5791_1_1702 p) (ec83087_5791_1_2624 p)) (ec83087_5791_1_6160 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) (Nat.mul (Nat.succ (nat_lit 65535)) ec83087_5791_1_1400) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2610 p) ec83087_5791_1_1400 Bool.true (nat_lit 65535) (ec83087_5791_1_6201 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6215 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) ec83087_5791_1_1726 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) (Nat.add ec83087_5791_1_1484 ec83087_5791_1_1726) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2610 p) ec83087_5791_1_1484 ec83087_5791_1_1726 Bool.true Bool.true (ec83087_5791_1_6214 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_1576 (ec83087_5791_1_1381 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 179753369602640) ec83087_5791_1_637 (ec83087_5791_1_2768 p) (Nat.add ec83087_5791_1_2032 ec83087_5791_1_1978) ec83087_5791_1_1576 (ec83087_5791_1_1381 p) (Nat.add ec83087_5791_1_1062 ec83087_5791_1_1197) (ec83087_5791_1_720 ec83087_5791_1_319) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2929 p) ec83087_5791_1_465 ec83087_5791_1_1323 ec83087_5791_1_1062 ec83087_5791_1_1197 (ec83087_5791_1_2931 p ec83087_5791_1_101 ec83087_5791_1_465 ec83087_5791_1_745 (ec83087_5791_1_4541 p)) (ec83087_5791_1_2939 p ec83087_5791_1_1289 ec83087_5791_1_1128 (nat_lit 64) (ec83087_5791_1_2931 p ec83087_5791_1_185 ec83087_5791_1_1289 ec83087_5791_1_1384 (ec83087_5791_1_4272 p)))) (ec83087_5791_1_2919 p ec83087_5791_1_319 (ec83087_5791_1_1381 p) ec83087_5791_1_2018 (ec83087_5791_1_2918 p)) (nat_lit 9) ((by decide +kernel)) (ec83087_5791_1_6167 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1315 p) ec83087_5791_1_534 → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec83087_5791_1_1315 p) ec83087_5791_1_534) (ec83087_5791_1_1381 p) ec83087_5791_1_1576 (ec83087_5791_1_303 (ec83087_5791_1_1315 p) ec83087_5791_1_280 ((ec83087_5791_1_1183 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_1355 p) (ec83087_5791_1_248 p) (ec83087_5791_1_1376 p) (ec83087_5791_1_12 p)))) (ec83087_5791_1_6236 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_1315 p) ec83087_5791_1_534 (ec83087_5791_1_6242 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) (ec83087_5791_1_6243 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6247 p (ec83087_5791_1_2481 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_661 (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) (ec83087_5791_1_6257 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_534 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6260 p (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2610 p) (Nat.add ec83087_5791_1_1484 ec83087_5791_1_1726) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6215 p (ec83087_5791_1_2651 p (ec83087_5791_1_1439 p) (ec83087_5791_1_1549 p) ec83087_5791_1_1165 ec83087_5791_1_1362 (ec83087_5791_1_2671 p (ec83087_5791_1_1381 p) ec83087_5791_1_1020 (nat_lit 65536) (ec83087_5791_1_2620 p ec83087_5791_1_177 (ec83087_5791_1_1381 p) (ec83087_5791_1_1702 p) (ec83087_5791_1_2624 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_2610 p) (ec83087_5791_1_1315 p) ec83087_5791_1_451 ec83087_5791_1_746 ec83087_5791_1_767 (ec83087_5791_1_2617 p ec83087_5791_1_94 (ec83087_5791_1_1315 p) ec83087_5791_1_914 (ec83087_5791_1_4056 p)) (ec83087_5791_1_2891 p (nat_lit 1048576) (ec83087_5791_1_4549 p))) (ec83087_5791_1_1705 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2146 p) (Nat.add ec83087_5791_1_847 ec83087_5791_1_1048) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2146 p) ec83087_5791_1_534 (ec83087_5791_1_157 p) ec83087_5791_1_847 ec83087_5791_1_1048 (ec83087_5791_1_2171 p ec83087_5791_1_280 ec83087_5791_1_646 (nat_lit 18446744073709551616) (ec83087_5791_1_2147 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468004)) (ec83087_5791_1_4184 p))) (ec83087_5791_1_2134 p ec83087_5791_1_194 (ec83087_5791_1_157 p) (ec83087_5791_1_1658 p) (ec83087_5791_1_2163 p)) (ec83087_5791_1_6262 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2146 p) (Nat.mul (Nat.succ (nat_lit 999)) ec83087_5791_1_1427) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2146 p) ec83087_5791_1_1427 Bool.true (nat_lit 999) (ec83087_5791_1_6282 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2146 p) ec83087_5791_1_1449 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2146 p) (Nat.add ec83087_5791_1_1487 ec83087_5791_1_1449) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2146 p) ec83087_5791_1_1487 ec83087_5791_1_1449 Bool.true Bool.false (ec83087_5791_1_6284 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_490 (ec83087_5791_1_1315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 48357032784585166988247302148) ec83087_5791_1_409 (ec83087_5791_1_2401 p) (Nat.add ec83087_5791_1_1484 ec83087_5791_1_1726) ec83087_5791_1_490 (ec83087_5791_1_1315 p) (Nat.mul (nat_lit 12089258196146291747060711424) ec83087_5791_1_590) (ec83087_5791_1_517 ec83087_5791_1_94) (ec83087_5791_1_2891 p (nat_lit 12089258196146291747060711424) (ec83087_5791_1_4549 p)) (ec83087_5791_1_2620 p ec83087_5791_1_94 (ec83087_5791_1_1315 p) ec83087_5791_1_914 (ec83087_5791_1_4056 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6276 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) → @LT.lt Real Real.instLT ec83087_5791_1_490 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_580 (ec83087_5791_1_1315 p) (ec83087_5791_1_1417 p) (ec83087_5791_1_6302 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_490 (ec83087_5791_1_1417 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6303 p (ec83087_5791_1_2481 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) → @LT.lt Real Real.instLT ec83087_5791_1_490 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_580 (ec83087_5791_1_1417 p) (ec83087_5791_1_157 p) (ec83087_5791_1_6308 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2146 p) (Nat.add ec83087_5791_1_1487 ec83087_5791_1_1449) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6288 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2146 p) (ec83087_5791_1_273 p) (ec83087_5791_1_1304 p) ec83087_5791_1_1155 ec83087_5791_1_758 (ec83087_5791_1_2171 p (ec83087_5791_1_157 p) ec83087_5791_1_1090 (nat_lit 1000) (ec83087_5791_1_2147 p ec83087_5791_1_194 (ec83087_5791_1_157 p) (ec83087_5791_1_1658 p) (ec83087_5791_1_2163 p))) (ec83087_5791_1_2134 p ec83087_5791_1_132 (ec83087_5791_1_1304 p) ec83087_5791_1_900 (ec83087_5791_1_3767 p)) (ec83087_5791_1_1109 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_490 (ec83087_5791_1_157 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6309 p (ec83087_5791_1_2049 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2156 p) (Nat.add ec83087_5791_1_919 ec83087_5791_1_770) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2156 p) ec83087_5791_1_490 (ec83087_5791_1_157 p) ec83087_5791_1_919 ec83087_5791_1_770 (ec83087_5791_1_2177 p ec83087_5791_1_280 ec83087_5791_1_566 (nat_lit 12089258196146291747060711424) (ec83087_5791_1_2150 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917687775048236426855004)) (ec83087_5791_1_4106 p))) (ec83087_5791_1_2130 p ec83087_5791_1_124 (ec83087_5791_1_157 p) ec83087_5791_1_808 (ec83087_5791_1_3773 p)) (ec83087_5791_1_6318 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_528 (ec83087_5791_1_1304 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 73786976294838206468004) ec83087_5791_1_347 (ec83087_5791_1_1926 p) (Nat.add ec83087_5791_1_1487 ec83087_5791_1_1449) ec83087_5791_1_528 (ec83087_5791_1_1304 p) (Nat.mul (nat_lit 18446744073709551616000) ec83087_5791_1_587) (ec83087_5791_1_463 ec83087_5791_1_132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2146 p) ec83087_5791_1_280 ec83087_5791_1_587 (nat_lit 18446744073709551616000) (ec83087_5791_1_2134 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468004)) (ec83087_5791_1_4184 p))) (ec83087_5791_1_2147 p ec83087_5791_1_132 (ec83087_5791_1_1304 p) ec83087_5791_1_900 (ec83087_5791_1_3767 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6310 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2156 p) (Nat.mul (Nat.succ (nat_lit 149)) ec83087_5791_1_1342) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2156 p) ec83087_5791_1_1342 Bool.true (nat_lit 149) (ec83087_5791_1_6346 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) → @LT.lt Real Real.instLT ec83087_5791_1_528 (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_528 (ec83087_5791_1_1304 p) (ec83087_5791_1_152 p) (ec83087_5791_1_6353 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_528 (ec83087_5791_1_152 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6355 p (ec83087_5791_1_2028 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2156 p) ec83087_5791_1_1460 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2156 p) (Nat.add ec83087_5791_1_1438 ec83087_5791_1_1460) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2156 p) ec83087_5791_1_1438 ec83087_5791_1_1460 Bool.true Bool.false (ec83087_5791_1_6354 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2156 p) (Nat.add ec83087_5791_1_1438 ec83087_5791_1_1460) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6357 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2156 p) (ec83087_5791_1_282 p) (ec83087_5791_1_1308 p) ec83087_5791_1_972 ec83087_5791_1_1041 (ec83087_5791_1_2177 p (ec83087_5791_1_157 p) ec83087_5791_1_794 (nat_lit 150) (ec83087_5791_1_2150 p ec83087_5791_1_124 (ec83087_5791_1_157 p) ec83087_5791_1_808 (ec83087_5791_1_3773 p))) (ec83087_5791_1_2130 p ec83087_5791_1_213 (ec83087_5791_1_1308 p) (ec83087_5791_1_1278 p) (ec83087_5791_1_2125 p)) (ec83087_5791_1_1103 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2135 p) (Nat.add ec83087_5791_1_771 ec83087_5791_1_981) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_5791_1_2135 p) ec83087_5791_1_528 (ec83087_5791_1_152 p) ec83087_5791_1_771 ec83087_5791_1_981 (ec83087_5791_1_2182 p ec83087_5791_1_280 ec83087_5791_1_635 (nat_lit 18446744073709551616000) (ec83087_5791_1_2116 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392016)) (ec83087_5791_1_4191 p))) (ec83087_5791_1_2113 p ec83087_5791_1_198 (ec83087_5791_1_152 p) (ec83087_5791_1_1661 p) (ec83087_5791_1_2129 p)) (ec83087_5791_1_6356 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2135 p) (Nat.mul (Nat.succ (nat_lit 2)) ec83087_5791_1_1406) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_2135 p) ec83087_5791_1_1406 Bool.true (nat_lit 2) (ec83087_5791_1_6366 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2135 p) ec83087_5791_1_1440 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2135 p) (Nat.add ec83087_5791_1_1481 ec83087_5791_1_1440) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_2135 p) ec83087_5791_1_1481 ec83087_5791_1_1440 Bool.true Bool.false (ec83087_5791_1_6377 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_472 (ec83087_5791_1_1308 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7253554917687775048236426855004) ec83087_5791_1_387 (ec83087_5791_1_1924 p) (Nat.add ec83087_5791_1_1438 ec83087_5791_1_1460) ec83087_5791_1_472 (ec83087_5791_1_1308 p) (Nat.mul (nat_lit 1813388729421943762059106713600) ec83087_5791_1_699) (ec83087_5791_1_435 ec83087_5791_1_213) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2156 p) ec83087_5791_1_280 ec83087_5791_1_699 (nat_lit 1813388729421943762059106713600) (ec83087_5791_1_2130 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554917687775048236426855004)) (ec83087_5791_1_4106 p))) (ec83087_5791_1_2150 p ec83087_5791_1_213 (ec83087_5791_1_1308 p) (ec83087_5791_1_1278 p) (ec83087_5791_1_2125 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6365 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2135 p) (Nat.add ec83087_5791_1_1481 ec83087_5791_1_1440) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6386 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_2135 p) (ec83087_5791_1_308 p) (ec83087_5791_1_1299 p) ec83087_5791_1_1168 ec83087_5791_1_923 (ec83087_5791_1_2182 p (ec83087_5791_1_152 p) ec83087_5791_1_1073 (nat_lit 3) (ec83087_5791_1_2116 p ec83087_5791_1_198 (ec83087_5791_1_152 p) (ec83087_5791_1_1661 p) (ec83087_5791_1_2129 p))) (ec83087_5791_1_2113 p ec83087_5791_1_78 (ec83087_5791_1_1299 p) ec83087_5791_1_772 (ec83087_5791_1_3772 p)) (ec83087_5791_1_1104 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_6440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_525 (ec83087_5791_1_1299 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 221360928884514619392016) ec83087_5791_1_342 (ec83087_5791_1_1920 p) (Nat.add ec83087_5791_1_1481 ec83087_5791_1_1440) ec83087_5791_1_525 (ec83087_5791_1_1299 p) (Nat.mul (nat_lit 55340232221128654848000) ec83087_5791_1_596) (ec83087_5791_1_521 ec83087_5791_1_78) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_2135 p) ec83087_5791_1_280 ec83087_5791_1_596 (nat_lit 55340232221128654848000) (ec83087_5791_1_2113 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619392016)) (ec83087_5791_1_4191 p))) (ec83087_5791_1_2116 p ec83087_5791_1_78 (ec83087_5791_1_1299 p) ec83087_5791_1_772 (ec83087_5791_1_3772 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_6403 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) → @LT.lt Real Real.instLT ec83087_5791_1_525 (ec83087_5791_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 ec83087_5791_1_525 (ec83087_5791_1_1299 p) (ec83087_5791_1_362 p) (ec83087_5791_1_6440 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_525 (ec83087_5791_1_362 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6441 p (ec83087_5791_1_3759 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_1095 ec83087_5791_1_1232) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3068 p ec83087_5791_1_472 (ec83087_5791_1_1308 p) ec83087_5791_1_1095 ec83087_5791_1_1232 (ec83087_5791_1_3296 p (nat_lit 1813388729421943762059106713600) (ec83087_5791_1_4781 p)) (ec83087_5791_1_3048 p ec83087_5791_1_327 (ec83087_5791_1_1308 p) (ec83087_5791_1_2264 p) (ec83087_5791_1_3049 p)) (ec83087_5791_1_6396 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) ec83087_5791_1_1906 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_1560 ec83087_5791_1_1906) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3073 p ec83087_5791_1_1560 ec83087_5791_1_1906 Bool.true Bool.false (ec83087_5791_1_6445 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_994 ec83087_5791_1_999) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3068 p ec83087_5791_1_525 (ec83087_5791_1_362 p) ec83087_5791_1_994 ec83087_5791_1_999 (ec83087_5791_1_3296 p (nat_lit 55340232221128654848000) (ec83087_5791_1_4781 p)) (ec83087_5791_1_3048 p ec83087_5791_1_119 (ec83087_5791_1_362 p) ec83087_5791_1_799 (ec83087_5791_1_4608 p)) (ec83087_5791_1_6444 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) ec83087_5791_1_2650 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_1441 ec83087_5791_1_2650) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_3073 p ec83087_5791_1_1441 ec83087_5791_1_2650 Bool.true Bool.true (ec83087_5791_1_6490 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_6512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_1560 ec83087_5791_1_1906) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6450 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_5791_1_3046 p) (ec83087_5791_1_1501 p) (ec83087_5791_1_1601 p) ec83087_5791_1_1548 ec83087_5791_1_1158 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_5791_1_3046 p) (ec83087_5791_1_362 p) (ec83087_5791_1_1308 p) ec83087_5791_1_1091 ec83087_5791_1_1207 (ec83087_5791_1_3056 p ec83087_5791_1_119 (ec83087_5791_1_362 p) ec83087_5791_1_799 (ec83087_5791_1_4608 p)) (ec83087_5791_1_3056 p ec83087_5791_1_327 (ec83087_5791_1_1308 p) (ec83087_5791_1_2264 p) (ec83087_5791_1_3049 p))) (ec83087_5791_1_3048 p ec83087_5791_1_209 (ec83087_5791_1_1601 p) (ec83087_5791_1_1322 p) (ec83087_5791_1_4330 p)) (ec83087_5791_1_4306 p))

omit fit hP hm hL in
private theorem ec83087_5791_1_7297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3046 p) (Nat.add ec83087_5791_1_1441 ec83087_5791_1_2650) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_5791_1_6492 p (ec83087_5791_1_6512 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_5791_1_473 (ec83087_5791_1_1601 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 7253555139048703932751046246412) ec83087_5791_1_651 (ec83087_5791_1_2877 p) (Nat.add ec83087_5791_1_1441 ec83087_5791_1_2650) ec83087_5791_1_473 (ec83087_5791_1_1601 p) (Nat.mul (nat_lit 1813388784762175983187761561600) ec83087_5791_1_902) (ec83087_5791_1_714 ec83087_5791_1_209) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_3046 p) ec83087_5791_1_280 ec83087_5791_1_902 (nat_lit 1813388784762175983187761561600) (ec83087_5791_1_3048 p (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253555139048703932751046246412)) (ec83087_5791_1_4719 p))) (ec83087_5791_1_3056 p ec83087_5791_1_209 (ec83087_5791_1_1601 p) (ec83087_5791_1_1322 p) (ec83087_5791_1_4330 p)) (nat_lit 0) ((by decide +kernel)) (ec83087_5791_1_7297 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.add ec83087_5791_1_1036 ec83087_5791_1_1233) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3820 p m ν t ec83087_5791_1_473 (ec83087_5791_1_1601 p) ec83087_5791_1_1036 ec83087_5791_1_1233 (ec83087_5791_1_3821 p m ν t ec83087_5791_1_280 ec83087_5791_1_785 (nat_lit 1813388784762175983187761561600) (ec83087_5791_1_3814 p m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72535551390487039327510462464280)) (ec83087_5791_1_4899 p m ν t))) (ec83087_5791_1_3811 p m ν t ec83087_5791_1_326 (ec83087_5791_1_1601 p) (ec83087_5791_1_3201 m ν t) (ec83087_5791_1_3813 p m ν t)) (ec83087_5791_1_7328 p)

omit fit hP hm hL in
private theorem ec83087_5791_1_7362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.mul (Nat.succ (nat_lit 9)) ec83087_5791_1_1542) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3816 p m ν t ec83087_5791_1_1542 Bool.true (nat_lit 9) (ec83087_5791_1_7358 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_7374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) ec83087_5791_1_2011 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.add ec83087_5791_1_1609 ec83087_5791_1_2011) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3815 p m ν t ec83087_5791_1_1609 ec83087_5791_1_2011 Bool.true Bool.false (ec83087_5791_1_7362 p m ν t)

omit fit hP hm hL in
private theorem ec83087_5791_1_8788 :
    ∀ (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2888 m ν t) (Nat.add k l) Bool.true :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2909 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8789 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2883 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8794 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2890 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8796 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_70 ec83087_5791_1_776 :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_4254 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8800 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_2885 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8807 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_4964 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8812 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_326 (ec83087_5791_1_3201 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_4628 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8827 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3821 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8830 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3811 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8845 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) ec83087_5791_1_280 ec83087_5791_1_868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3908 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8852 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_211 ec83087_5791_1_1671 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_4834 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8877 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3814 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8895 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_3816 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8973 :
    ∀ (m ν : Nat) (t : Int) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_2888 m ν t) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_2888 m ν t) (Nat.add k l) Bool.true :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8788 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8976 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8794 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8978 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8789 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8983 :
    ∀ (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14507110278097407865502092492780) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14507110278097407865502092492780) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14507110278097407865502092492780) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_175 d) :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8800 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_8984 :
    ∀ (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) ec83087_5791_1_70 ec83087_5791_1_776 :=
  fun (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8796 m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9005 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_5791_1_3809 p m ν t) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8895 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9022 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_211 ec83087_5791_1_1671 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8852 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9036 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8830 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9043 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) ec83087_5791_1_326 (ec83087_5791_1_3201 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8812 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9054 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (d : Nat) (x : Real) (t_1 : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72535551390487039327510462464280) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72535551390487039327510462464280) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72535551390487039327510462464280) d x t_1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_5791_1_705 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8877 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9056 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t)) ec83087_5791_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_5791_1_705 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8807 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9062 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) ec83087_5791_1_280 ec83087_5791_1_868 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_5791_1_280) (Nat.mul n ec83087_5791_1_868) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8845 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9067 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_5791_1_3809 p m ν t) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (t : Int) ↦ ec83087_5791_1_8827 p m ν t

omit fit hP hm hL in
private theorem ec83087_5791_1_9116_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int), Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_8981 m ν t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (m ν : Nat) (ℓ : @Subtype Nat fun (x : Nat) ↦ @Membership.mem Nat (Finset Nat) (@SetLike.instMembership (Finset Nat) Nat (@Finset.instSetLike Nat)) (OAI.NumberTheory.ABC.Effective.Params.primes p) x) (t : Int) (h : Not (@LE.le Real Real.instLE (ec83087_5791_1_3738 p m ν ℓ t) (ec83087_5791_1_1534 p))) (h_1 : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec83087_5791_1_8890 p m ν ℓ) (ec83087_5791_1_1534 p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe_q842 (ec83087_5791_1_8981 m ν t) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_5662 m ν t (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 14507110278097407865502092492780) ec83087_5791_1_175 (ec83087_5791_1_2801 m ν t) (Nat.add ec83087_5791_1_1311 ec83087_5791_1_959) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_5791_1_8974 m ν t) (nat_lit 0) (ec83087_5791_1_294 ec83087_5791_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (ec83087_5791_1_8986 m ν t)) (ec83087_5791_1_8983 m ν t ec83087_5791_1_70 (ec83087_5791_1_8974 m ν t) ec83087_5791_1_776 (ec83087_5791_1_8978 m ν t)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_5791_1_8986 m ν t) ec83087_5791_1_1311 ec83087_5791_1_959 Bool.true Bool.true (ec83087_5791_1_8973 m ν t ec83087_5791_1_469 (ec83087_5791_1_8979 m ν t) ec83087_5791_1_619 ec83087_5791_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_5791_1_8986 m ν t) ec83087_5791_1_280 ec83087_5791_1_368 (nat_lit 3626777569524351966375523123193) (ec83087_5791_1_8983 m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507110278097407865502092492780)) (ec83087_5791_1_8984 m ν t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_5791_1_8986 m ν t) (ec83087_5791_1_8974 m ν t) ec83087_5791_1_567 (nat_lit 2) (ec83087_5791_1_8976 m ν t ec83087_5791_1_70 (ec83087_5791_1_8974 m ν t) ec83087_5791_1_776 (ec83087_5791_1_8978 m ν t))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 72535551390487039327510462464280) ec83087_5791_1_705 (ec83087_5791_1_3729 p m ν t) (Nat.add ec83087_5791_1_1581 ec83087_5791_1_2788) ec83087_5791_1_469 (ec83087_5791_1_8979 m ν t) (Nat.mul (nat_lit 3626777569524351966375523123193) ec83087_5791_1_868) (Nat.mul (nat_lit 2) ec83087_5791_1_1135) (ec83087_5791_1_9062 p m ν t (nat_lit 3626777569524351966375523123193) (ec83087_5791_1_9056 p m ν t)) (ec83087_5791_1_9067 p m ν t (ec83087_5791_1_8974 m ν t) ec83087_5791_1_1135 (nat_lit 2) (ec83087_5791_1_9054 p m ν t ec83087_5791_1_211 (ec83087_5791_1_8974 m ν t) ec83087_5791_1_1671 (ec83087_5791_1_9043 p m ν t))) (nat_lit 4) ((by decide +kernel)) (ec83087_5791_1_3815 p m ν t ec83087_5791_1_1581 ec83087_5791_1_2788 Bool.true Bool.true (ec83087_5791_1_9005 p m ν t ec83087_5791_1_1511 Bool.true (nat_lit 4) (ec83087_5791_1_3820 p m ν t ec83087_5791_1_1324 ec83087_5791_1_461 ec83087_5791_1_1161 ec83087_5791_1_1023 (ec83087_5791_1_9067 p m ν t ec83087_5791_1_1289 ec83087_5791_1_1006 (nat_lit 10) (ec83087_5791_1_9054 p m ν t ec83087_5791_1_109 ec83087_5791_1_1289 ec83087_5791_1_853 (ec83087_5791_1_9022 p m ν t))) (ec83087_5791_1_9062 p m ν t (nat_lit 7) (ec83087_5791_1_9056 p m ν t)) ec83087_5791_1_4927)) (ec83087_5791_1_7374 p m ν t (ec83087_5791_1_9005 p m ν t ec83087_5791_1_1968 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_5791_1_9073 p m ν t) (ec83087_5791_1_1601 p) (ec83087_5791_1_2910 m ν t) ec83087_5791_1_1204 ec83087_5791_1_1559 (ec83087_5791_1_9054 p m ν t ec83087_5791_1_326 (ec83087_5791_1_1601 p) (ec83087_5791_1_3201 m ν t) (ec83087_5791_1_3813 p m ν t)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_5791_1_9073 p m ν t) (ec83087_5791_1_8974 m ν t) ec83087_5791_1_1356 ec83087_5791_1_1141 ec83087_5791_1_1121 (ec83087_5791_1_9036 p m ν t ec83087_5791_1_211 (ec83087_5791_1_8974 m ν t) ec83087_5791_1_1671 (ec83087_5791_1_9043 p m ν t)) (ec83087_5791_1_3822 p m ν t ec83087_5791_1_1289 ec83087_5791_1_985 (nat_lit 5) (ec83087_5791_1_9036 p m ν t ec83087_5791_1_109 ec83087_5791_1_1289 ec83087_5791_1_853 (ec83087_5791_1_9022 p m ν t)))) (ec83087_5791_1_9112_q842 p m ν ℓ t h h_1))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_5791_1_8986 m ν t) ec83087_5791_1_681 Bool.true (nat_lit 3626777569524351966375523123192) (ec83087_5791_1_8973 m ν t OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_5791_1_280 (nat_lit 0) ec83087_5791_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_5791_1_8986 m ν t)) (ec83087_5791_1_8976 m ν t (nat_lit 1) ec83087_5791_1_280 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14507110278097407865502092492780)) (ec83087_5791_1_8984 m ν t)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)))))

end

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842_oai
