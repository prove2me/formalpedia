-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:56:48.574478+00:00
-- url     : https://prove2.me/submissions/3abd0abf-6364-4090-a2ef-af419fda18b4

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
import Definitions.hex_54.hex_29.Def_OAIQ842AE017
import Theorems.hex_5d.hex_21.Thm_OAI_NumberTheory_ABC_Effective_Fold_card_q842
import Theorems.hex_fd.hex_ed.Thm_OAI_NumberTheory_ABC_Effective_Fold_ec83087_7351_1g4_612_q842
import Theorems.hex_df.hex_96.Thm_OAI_NumberTheory_ABC_Effective_Fold_initial_match_q842
import Theorems.hex_69.hex_ba.Thm_OAI_NumberTheory_ABC_Effective_Fold_repair_q842
import Theorems.hex_50.hex_45.Thm_OAI_NumberTheory_ABC_Effective_Params_bounds_q842
import Theorems.hex_dd.hex_4d.Thm_OAI_NumberTheory_ABC_Transport_EvenFibers_fst_q842
import Theorems.hex_4e.hex_04.Thm_OAI_NumberTheory_ABC_Transport_Hermite_choose_parameters_q842
import Theorems.hex_ab.hex_71.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_natNLe_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_ac.hex_b9.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLt_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
import Theorems.hex_d0.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addP_q842
import Theorems.hex_86.hex_03.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomM_q842
import Theorems.hex_b7.hex_74.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_atomP_q842
import Theorems.hex_1f.hex_24.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_concludeLT_q842
import Theorems.hex_b9.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_finish_q842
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
import Theorems.hex_c4.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_eqLe_q842
import Theorems.hex_e7.hex_af.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_RealTerm_notLt_q842
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_29.hex_83.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kinv_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_32.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_inv_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_47.hex_30.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_mul_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_d1.hex_ac.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_exp_false_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_e4.hex_e6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_rules_q842
import Theorems.hex_2c.hex_f7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_log_two_false_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_0c.hex_62.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEvenRules_q842
import Theorems.hex_54.hex_bf.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_powEven_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_51.hex_c7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainWW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842
import Theorems.hex_2c.hex_3e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_revLt_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_CongruenceBridge
attribute [-instance] _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAmbient _root_.OAI.NumberTheory.ABC.Decoder.instFintypeAperture _root_.OAI.NumberTheory.ABC.Decoder.instNonemptyAmbient _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg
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

section

variable {M I J : Type} [Fintype I] [Fintype J] {h e d : ℝ}

private lemma match_mono {x y : I → M} (m : Match x y e) (he : e ≤ d) :
    Match x y d :=
  m.imp fun _ hi => hi.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end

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

omit fit hm hL in
private theorem ec83087_4450_1_158 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel))

end

private theorem ec83087_7351_1g2_98 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_7351_1g2_62), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 s ec83087_7351_1g2_62 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 25508) ec83087_7351_1g2_62

private theorem ec83087_7351_1g2_104 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_7351_1g2_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 25508) ec83087_7351_1g2_62

private theorem ec83087_7351_1g2_109 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec83087_7351_1g2_59) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 68) ec83087_7351_1g2_59 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 68) ec83087_7351_1g2_59

private theorem ec83087_7351_1g2_110 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec83087_7351_1g2_59), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 s ec83087_7351_1g2_59 s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 68) ec83087_7351_1g2_59

private theorem ec83087_7351_1g2_114 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec83087_7351_1g2_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 68) ec83087_7351_1g2_59

private theorem ec83087_7351_1g2_119 :
    ∀ (slots : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_7351_1g2_62) (k : Nat) (x y : Real) (kx ky : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 slots) x kx → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 slots) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) ky → ∀ (n : Nat), @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 25508) ec83087_7351_1g2_62 (Nat.add k (Nat.mul (Nat.succ n) (Nat.add ky kx)))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 slots) k Bool.true → @LT.lt Real Real.instLT x y :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 25508) ec83087_7351_1g2_62

private theorem ec83087_7351_1g2_124 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_7351_1g2_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 s) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 25508) ec83087_7351_1g2_62

private theorem ec83087_7351_1g2_129 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec83087_7351_1g2_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 s d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 68) ec83087_7351_1g2_59

private theorem ec83087_7351_1g2_130 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) ec83087_7351_1g2_59) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 68) ec83087_7351_1g2_59

private theorem ec83087_7351_1g2_132 :
    ∀ (s : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec83087_7351_1g2_62) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 s (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 s) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_62 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 25508) ec83087_7351_1g2_62

private theorem ec83087_7351_1g2_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_7351_1g2_240 ec83087_7351_1g2_28) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_7351_1g2_28) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_7351_1g2_28) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_7351_1g2_240 ec83087_7351_1g2_28 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_7351_1g2_331 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  ec83087_7351_1g2_114 ec83087_7351_1g2_308

private theorem ec83087_7351_1g2_332 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 ec83087_7351_1g2_64 ec83087_7351_1g2_307 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307

private theorem ec83087_7351_1g2_333 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307

private theorem ec83087_7351_1g2_334 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_64 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307

private theorem ec83087_7351_1g2_336 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 ec83087_7351_1g2_74 ec83087_7351_1g2_305 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305

private theorem ec83087_7351_1g2_337 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305

private theorem ec83087_7351_1g2_338 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 ec83087_7351_1g2_59 ec83087_7351_1g2_308 :=
  ec83087_7351_1g2_110 ec83087_7351_1g2_308

private theorem ec83087_7351_1g2_341 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 d t :=
  ec83087_7351_1g2_129 ec83087_7351_1g2_308

private theorem ec83087_7351_1g2_342 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307

private theorem ec83087_7351_1g2_343 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305

private theorem ec83087_7351_1g2_345 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 176) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 176) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 176) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_74 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305

private theorem ec83087_7351_1g2_346 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  ec83087_7351_1g2_130 ec83087_7351_1g2_308

private theorem ec83087_7351_1g2_347 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_340 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_340 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_340

private theorem ec83087_7351_1g2_348 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_335 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_335 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_335

private theorem ec83087_7351_1g2_349 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_330 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_330

private theorem ec83087_7351_1g2_351 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_330

private theorem ec83087_7351_1g2_353 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_335 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_335 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_335

private theorem ec83087_7351_1g2_354 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_330 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_330 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_330

private theorem ec83087_7351_1g2_355 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_335 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_335 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_335

private theorem ec83087_7351_1g2_359 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324

private theorem ec83087_7351_1g2_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_62 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_124 (ec83087_7351_1g2_315 p)

private theorem ec83087_7351_1g2_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_104 (ec83087_7351_1g2_315 p)

private theorem ec83087_7351_1g2_362 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 ec83087_7351_1g2_27 ec83087_7351_1g2_324 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324

private theorem ec83087_7351_1g2_363 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324

private theorem ec83087_7351_1g2_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_98 (ec83087_7351_1g2_315 p)

private theorem ec83087_7351_1g2_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_62 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_132 (ec83087_7351_1g2_315 p)

private theorem ec83087_7351_1g2_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_356 p)

private theorem ec83087_7351_1g2_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_356 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_356 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_356 p)

private theorem ec83087_7351_1g2_368 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_358

private theorem ec83087_7351_1g2_370 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_358 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_358 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_358

private theorem ec83087_7351_1g2_382 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 ec83087_7351_1g2_102 ec83087_7351_1g2_357 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357

private theorem ec83087_7351_1g2_383 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357

private theorem ec83087_7351_1g2_384 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357

private theorem ec83087_7351_1g2_386 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_102 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357

private theorem ec83087_7351_1g2_387 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_385

private theorem ec83087_7351_1g2_389 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_385

private theorem ec83087_7351_1g2_390 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_385

private theorem ec83087_7351_1g2_391 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_385

private theorem ec83087_7351_1g2_392 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_385

private theorem ec83087_7351_1g2_393 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373

private theorem ec83087_7351_1g2_394 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375

private theorem ec83087_7351_1g2_395 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 ec83087_7351_1g2_67 ec83087_7351_1g2_374 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374

private theorem ec83087_7351_1g2_396 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_75 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375

private theorem ec83087_7351_1g2_397 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374

private theorem ec83087_7351_1g2_398 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374

private theorem ec83087_7351_1g2_399 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373

private theorem ec83087_7351_1g2_400 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 ec83087_7351_1g2_69 ec83087_7351_1g2_373 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373

private theorem ec83087_7351_1g2_401 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 108) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 108) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 108) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375

private theorem ec83087_7351_1g2_402 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_69 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373

private theorem ec83087_7351_1g2_404 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_67 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374

private theorem ec83087_7351_1g2_407 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 ec83087_7351_1g2_75 ec83087_7351_1g2_375 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375

private theorem ec83087_7351_1g2_408 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_405 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_405 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_405

private theorem ec83087_7351_1g2_409 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_406 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_406

private theorem ec83087_7351_1g2_411 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378

private theorem ec83087_7351_1g2_412 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_403 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_403

private theorem ec83087_7351_1g2_413 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_403 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_403

private theorem ec83087_7351_1g2_414 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_405 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_405 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_405

private theorem ec83087_7351_1g2_415 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 ec83087_7351_1g2_37 ec83087_7351_1g2_378 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378

private theorem ec83087_7351_1g2_416 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_406

private theorem ec83087_7351_1g2_417 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_405 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_405 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_405

private theorem ec83087_7351_1g2_418 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_37 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378

private theorem ec83087_7351_1g2_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 862060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 862060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 862060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_72 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)

private theorem ec83087_7351_1g2_420 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 ec83087_7351_1g2_34 ec83087_7351_1g2_379 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379

private theorem ec83087_7351_1g2_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)

private theorem ec83087_7351_1g2_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 862060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 862060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 862060) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_72 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)

private theorem ec83087_7351_1g2_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 862060) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 862060) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 862060) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)

private theorem ec83087_7351_1g2_425 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379

private theorem ec83087_7351_1g2_426 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_34 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379

private theorem ec83087_7351_1g2_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_427 p)

private theorem ec83087_7351_1g2_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_427 p)

private theorem ec83087_7351_1g2_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_427 p)

private theorem ec83087_7351_1g2_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_427 p)

private theorem ec83087_7351_1g2_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_427 p)

private theorem ec83087_7351_1g2_434 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7351_1g2_46 ec83087_7351_1g2_251) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@bne Bool (@instBEqOfDecidableEq Bool instDecidableEqBool) Bool.false Bool.false) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 1)) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (nat_lit 1) (nat_lit 4)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.mul_q842 ec83087_7351_1g2_46 ec83087_7351_1g2_251 Bool.false (nat_lit 1) (nat_lit 1) Bool.false (nat_lit 1) (nat_lit 4) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.inv_q842 ec83087_7351_1g2_237 Bool.false (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 4)))

private theorem ec83087_7351_1g2_439 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  ec83087_7351_1g2_114 ec83087_7351_1g2_435

private theorem ec83087_7351_1g2_440 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 d t :=
  ec83087_7351_1g2_129 ec83087_7351_1g2_435

private theorem ec83087_7351_1g2_441 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 ec83087_7351_1g2_59 ec83087_7351_1g2_435 :=
  ec83087_7351_1g2_110 ec83087_7351_1g2_435

private theorem ec83087_7351_1g2_442 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g2_46) ec83087_7351_1g2_164 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec83087_7351_1g2_46)) (Nat.mul n ec83087_7351_1g2_164) :=
  ec83087_7351_1g2_389 ec83087_7351_1g2_46 ec83087_7351_1g2_164

private theorem ec83087_7351_1g2_444 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  ec83087_7351_1g2_130 ec83087_7351_1g2_435

private theorem ec83087_7351_1g2_445 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_443

private theorem ec83087_7351_1g2_447 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_62 d) :=
  ec83087_7351_1g2_132 ec83087_7351_1g2_436

private theorem ec83087_7351_1g2_448 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 d t :=
  ec83087_7351_1g2_104 ec83087_7351_1g2_436

private theorem ec83087_7351_1g2_449 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_443 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_443 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_443

private theorem ec83087_7351_1g2_450 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 ec83087_7351_1g2_62 ec83087_7351_1g2_436 :=
  ec83087_7351_1g2_98 ec83087_7351_1g2_436

private theorem ec83087_7351_1g2_451 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_62 d) :=
  ec83087_7351_1g2_124 ec83087_7351_1g2_436

private theorem ec83087_7351_1g2_452 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_446

private theorem ec83087_7351_1g2_453 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_446 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec83087_7351_1g2_446 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_446

private theorem ec83087_7351_1g2_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_62 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_124 (ec83087_7351_1g2_437 p)

private theorem ec83087_7351_1g2_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_98 (ec83087_7351_1g2_437 p)

private theorem ec83087_7351_1g2_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_104 (ec83087_7351_1g2_437 p)

private theorem ec83087_7351_1g2_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_62 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_132 (ec83087_7351_1g2_437 p)

private theorem ec83087_7351_1g2_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_457 p)

private theorem ec83087_7351_1g2_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_457 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_457 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_457 p)

private theorem ec83087_7351_1g2_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_129 (ec83087_7351_1g2_438 p)

private theorem ec83087_7351_1g2_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_130 (ec83087_7351_1g2_438 p)

private theorem ec83087_7351_1g2_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_110 (ec83087_7351_1g2_438 p)

private theorem ec83087_7351_1g2_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_114 (ec83087_7351_1g2_438 p)

private theorem ec83087_7351_1g2_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_461 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_461 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_461 p)

private theorem ec83087_7351_1g2_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_130 (ec83087_7351_1g2_467 p)

private theorem ec83087_7351_1g2_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_114 (ec83087_7351_1g2_467 p)

private theorem ec83087_7351_1g2_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_110 (ec83087_7351_1g2_467 p)

private theorem ec83087_7351_1g2_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_129 (ec83087_7351_1g2_467 p)

private theorem ec83087_7351_1g2_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_473 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_473 p)

private theorem ec83087_7351_1g2_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_473 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_473 p)

private theorem ec83087_7351_1g2_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_114 (ec83087_7351_1g2_476 p)

private theorem ec83087_7351_1g2_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_110 (ec83087_7351_1g2_476 p)

private theorem ec83087_7351_1g2_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_59 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_130 (ec83087_7351_1g2_476 p)

private theorem ec83087_7351_1g2_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_129 (ec83087_7351_1g2_476 p)

private theorem ec83087_7351_1g2_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_480 p)

private theorem ec83087_7351_1g2_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_480 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_480 p)

private theorem ec83087_7351_1g2_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g2_480 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g2_480 p)

private theorem ec83087_7351_1g2_485 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 ec83087_7351_1g2_35 ec83087_7351_1g2_247 :=
  ec83087_7351_1g2_342 ec83087_7351_1g2_35 ec83087_7351_1g2_25 ec83087_7351_1g2_247 ec83087_7351_1g2_332

private theorem ec83087_7351_1g2_486 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 ec83087_7351_1g2_43 ec83087_7351_1g2_246 :=
  ec83087_7351_1g2_341 ec83087_7351_1g2_43 ec83087_7351_1g2_22 ec83087_7351_1g2_246 ec83087_7351_1g2_338

private theorem ec83087_7351_1g2_487 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 ec83087_7351_1g2_29 ec83087_7351_1g2_244 :=
  ec83087_7351_1g2_343 ec83087_7351_1g2_29 ec83087_7351_1g2_22 ec83087_7351_1g2_244 ec83087_7351_1g2_336

private theorem ec83087_7351_1g2_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) ec83087_7351_1g2_42 (ec83087_7351_1g2_248 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_361 p ec83087_7351_1g2_42 (ec83087_7351_1g2_73 p) (ec83087_7351_1g2_248 p) (ec83087_7351_1g2_364 p)

private theorem ec83087_7351_1g2_489 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 ec83087_7351_1g2_16 ec83087_7351_1g2_153 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 ec83087_7351_1g2_16 ec83087_7351_1g2_249 ec83087_7351_1g2_153 ec83087_7351_1g2_362

private theorem ec83087_7351_1g2_490 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 ec83087_7351_1g2_71 ec83087_7351_1g2_306 :=
  ec83087_7351_1g2_383 ec83087_7351_1g2_71 ec83087_7351_1g2_21 ec83087_7351_1g2_306 ec83087_7351_1g2_382

private theorem ec83087_7351_1g2_491 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 ec83087_7351_1g2_36 ec83087_7351_1g2_323 :=
  ec83087_7351_1g2_401 ec83087_7351_1g2_36 ec83087_7351_1g2_23 ec83087_7351_1g2_323 ec83087_7351_1g2_407

private theorem ec83087_7351_1g2_492 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 ec83087_7351_1g2_31 ec83087_7351_1g2_321 :=
  ec83087_7351_1g2_398 ec83087_7351_1g2_31 ec83087_7351_1g2_25 ec83087_7351_1g2_321 ec83087_7351_1g2_395

private theorem ec83087_7351_1g2_493 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 ec83087_7351_1g2_26 ec83087_7351_1g2_322 :=
  ec83087_7351_1g2_399 ec83087_7351_1g2_26 ec83087_7351_1g2_23 ec83087_7351_1g2_322 ec83087_7351_1g2_400

private theorem ec83087_7351_1g2_494 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 ec83087_7351_1g2_1 ec83087_7351_1g2_146 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 ec83087_7351_1g2_1 ec83087_7351_1g2_314 ec83087_7351_1g2_146 ec83087_7351_1g2_415

private theorem ec83087_7351_1g2_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) ec83087_7351_1g2_39 (ec83087_7351_1g2_327 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_423 p ec83087_7351_1g2_39 (ec83087_7351_1g2_40 p) (ec83087_7351_1g2_327 p) (ec83087_7351_1g2_421 p)

private theorem ec83087_7351_1g2_496 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_308 ec83087_7351_1g2_7 ec83087_7351_1g2_175 :=
  ec83087_7351_1g2_341 ec83087_7351_1g2_7 ec83087_7351_1g2_20 ec83087_7351_1g2_175 ec83087_7351_1g2_486

private theorem ec83087_7351_1g2_497 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 ec83087_7351_1g2_2 ec83087_7351_1g2_161 :=
  ec83087_7351_1g2_343 ec83087_7351_1g2_2 ec83087_7351_1g2_23 ec83087_7351_1g2_161 ec83087_7351_1g2_487

private theorem ec83087_7351_1g2_498 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 ec83087_7351_1g2_9 ec83087_7351_1g2_163 :=
  ec83087_7351_1g2_342 ec83087_7351_1g2_9 ec83087_7351_1g2_21 ec83087_7351_1g2_163 ec83087_7351_1g2_485

private theorem ec83087_7351_1g2_499 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 ec83087_7351_1g2_3 ec83087_7351_1g2_173 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 ec83087_7351_1g2_3 ec83087_7351_1g2_319 ec83087_7351_1g2_173 ec83087_7351_1g2_420

private theorem ec83087_7351_1g2_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_315 p) ec83087_7351_1g2_17 ec83087_7351_1g2_181 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_361 p ec83087_7351_1g2_17 (ec83087_7351_1g2_40 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_488 p)

private theorem ec83087_7351_1g2_501 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 ec83087_7351_1g2_43 ec83087_7351_1g2_381 :=
  ec83087_7351_1g2_440 ec83087_7351_1g2_43 ec83087_7351_1g2_20 ec83087_7351_1g2_381 ec83087_7351_1g2_441

private theorem ec83087_7351_1g2_502 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 ec83087_7351_1g2_42 ec83087_7351_1g2_242 :=
  ec83087_7351_1g2_448 ec83087_7351_1g2_42 ec83087_7351_1g2_328 ec83087_7351_1g2_242 ec83087_7351_1g2_450

private theorem ec83087_7351_1g2_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) ec83087_7351_1g2_42 (ec83087_7351_1g2_256 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_456 p ec83087_7351_1g2_42 ec83087_7351_1g2_328 (ec83087_7351_1g2_256 p) (ec83087_7351_1g2_455 p)

private theorem ec83087_7351_1g2_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) ec83087_7351_1g2_43 (ec83087_7351_1g2_350 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_462 p ec83087_7351_1g2_43 (ec83087_7351_1g2_250 p) (ec83087_7351_1g2_350 p) (ec83087_7351_1g2_464 p)

private theorem ec83087_7351_1g2_505 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 ec83087_7351_1g2_38 ec83087_7351_1g2_245 :=
  ec83087_7351_1g2_383 ec83087_7351_1g2_38 ec83087_7351_1g2_23 ec83087_7351_1g2_245 ec83087_7351_1g2_490

private theorem ec83087_7351_1g2_506 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 ec83087_7351_1g2_0 ec83087_7351_1g2_170 :=
  ec83087_7351_1g2_401 ec83087_7351_1g2_0 ec83087_7351_1g2_249 ec83087_7351_1g2_170 ec83087_7351_1g2_491

private theorem ec83087_7351_1g2_507 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 ec83087_7351_1g2_10 ec83087_7351_1g2_155 :=
  ec83087_7351_1g2_398 ec83087_7351_1g2_10 ec83087_7351_1g2_249 ec83087_7351_1g2_155 ec83087_7351_1g2_492

private theorem ec83087_7351_1g2_508 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 ec83087_7351_1g2_18 ec83087_7351_1g2_165 :=
  ec83087_7351_1g2_399 ec83087_7351_1g2_18 ec83087_7351_1g2_249 ec83087_7351_1g2_165 ec83087_7351_1g2_493

private theorem ec83087_7351_1g2_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) ec83087_7351_1g2_5 ec83087_7351_1g2_176 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_423 p ec83087_7351_1g2_5 (ec83087_7351_1g2_250 p) ec83087_7351_1g2_176 (ec83087_7351_1g2_495 p)

private theorem ec83087_7351_1g2_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) ec83087_7351_1g2_43 (ec83087_7351_1g2_352 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_472 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) (ec83087_7351_1g2_352 p) (ec83087_7351_1g2_471 p)

private theorem ec83087_7351_1g2_511 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 ec83087_7351_1g2_436 ec83087_7351_1g2_17 ec83087_7351_1g2_181 :=
  ec83087_7351_1g2_448 ec83087_7351_1g2_17 ec83087_7351_1g2_24 ec83087_7351_1g2_181 ec83087_7351_1g2_502

private theorem ec83087_7351_1g2_512 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 ec83087_7351_1g2_14 ec83087_7351_1g2_180 :=
  ec83087_7351_1g2_383 ec83087_7351_1g2_14 ec83087_7351_1g2_24 ec83087_7351_1g2_180 ec83087_7351_1g2_505

private theorem ec83087_7351_1g2_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) ec83087_7351_1g2_43 ec83087_7351_1g2_381 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_481 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) ec83087_7351_1g2_381 (ec83087_7351_1g2_478 p)

private theorem ec83087_7351_1g2_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 25508) ec83087_7351_1g2_62 (ec83087_7351_1g2_437 p) ec83087_7351_1g2_17 ec83087_7351_1g2_181 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_456 p ec83087_7351_1g2_17 (ec83087_7351_1g2_73 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_503 p)

private theorem ec83087_7351_1g2_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p)) ec83087_7351_1g2_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g2_72 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_422 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 862060)) (ec83087_7351_1g2_509 p)

private theorem ec83087_7351_1g2_516 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 ec83087_7351_1g2_435 ec83087_7351_1g2_7 ec83087_7351_1g2_175 :=
  ec83087_7351_1g2_440 ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 ec83087_7351_1g2_501

private theorem ec83087_7351_1g2_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_438 p) ec83087_7351_1g2_7 ec83087_7351_1g2_175 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_462 p ec83087_7351_1g2_7 (ec83087_7351_1g2_270 p) ec83087_7351_1g2_175 (ec83087_7351_1g2_504 p)

private theorem ec83087_7351_1g2_518 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g2_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g2_102 (nat_lit 1)) :=
  ec83087_7351_1g2_386 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_7351_1g2_512

private theorem ec83087_7351_1g2_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_467 p) ec83087_7351_1g2_7 (ec83087_7351_1g2_300 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_472 p ec83087_7351_1g2_7 ec83087_7351_1g2_46 (ec83087_7351_1g2_300 p) (ec83087_7351_1g2_510 p)

private theorem ec83087_7351_1g2_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 68) ec83087_7351_1g2_59 (ec83087_7351_1g2_476 p) ec83087_7351_1g2_7 ec83087_7351_1g2_175 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_481 p ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 (ec83087_7351_1g2_513 p)

private theorem ec83087_7351_1g2_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_385 (Nat.add ec83087_7351_1g2_313 ec83087_7351_1g2_468) (Bool.or Bool.true Bool.true) :=
  ec83087_7351_1g2_392 ec83087_7351_1g2_313 ec83087_7351_1g2_468 Bool.true Bool.true (ec83087_7351_1g2_391 ec83087_7351_1g2_309 Bool.true (nat_lit 12799) (ec83087_7351_1g2_387 ec83087_7351_1g2_95 ec83087_7351_1g2_50 ec83087_7351_1g2_195 ec83087_7351_1g2_235 (ec83087_7351_1g2_442 (nat_lit 69) ec83087_7351_1g2_518) (ec83087_7351_1g2_390 ec83087_7351_1g2_23 ec83087_7351_1g2_232 (nat_lit 100) (ec83087_7351_1g2_384 ec83087_7351_1g2_38 ec83087_7351_1g2_23 ec83087_7351_1g2_245 ec83087_7351_1g2_490)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1076) ec83087_7351_1g2_69 ec83087_7351_1g2_373 (Nat.add ec83087_7351_1g2_263 ec83087_7351_1g2_288) ec83087_7351_1g2_95 ec83087_7351_1g2_50 (Nat.mul (nat_lit 69) ec83087_7351_1g2_107) (Nat.mul (nat_lit 100) ec83087_7351_1g2_210) (ec83087_7351_1g2_412 ec83087_7351_1g2_46 ec83087_7351_1g2_107 (nat_lit 69) (ec83087_7351_1g2_402 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_7351_1g2_508)) (ec83087_7351_1g2_413 ec83087_7351_1g2_23 ec83087_7351_1g2_210 (nat_lit 100) (ec83087_7351_1g2_393 ec83087_7351_1g2_26 ec83087_7351_1g2_23 ec83087_7351_1g2_322 ec83087_7351_1g2_400)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_403 ec83087_7351_1g2_263 ec83087_7351_1g2_288 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_403 ec83087_7351_1g2_95 ec83087_7351_1g2_252 ec83087_7351_1g2_172 ec83087_7351_1g2_200 (ec83087_7351_1g2_413 ec83087_7351_1g2_46 ec83087_7351_1g2_97 (nat_lit 69) (ec83087_7351_1g2_393 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec83087_7351_1g2_508)) (ec83087_7351_1g2_412 ec83087_7351_1g2_249 ec83087_7351_1g2_160 (nat_lit 100) (ec83087_7351_1g2_402 ec83087_7351_1g2_18 ec83087_7351_1g2_249 ec83087_7351_1g2_165 ec83087_7351_1g2_493)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_403 ec83087_7351_1g2_266 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_403 ec83087_7351_1g2_249 ec83087_7351_1g2_23 ec83087_7351_1g2_167 ec83087_7351_1g2_213 (ec83087_7351_1g2_393 ec83087_7351_1g2_18 ec83087_7351_1g2_249 ec83087_7351_1g2_165 ec83087_7351_1g2_493) (ec83087_7351_1g2_402 ec83087_7351_1g2_26 ec83087_7351_1g2_23 ec83087_7351_1g2_322 ec83087_7351_1g2_400) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_7351_1g2_392 ec83087_7351_1g2_318 ec83087_7351_1g2_380 Bool.true Bool.false (ec83087_7351_1g2_391 ec83087_7351_1g2_311 Bool.true (nat_lit 99) (ec83087_7351_1g2_387 ec83087_7351_1g2_88 ec83087_7351_1g2_52 ec83087_7351_1g2_208 ec83087_7351_1g2_241 (ec83087_7351_1g2_442 (nat_lit 20493) ec83087_7351_1g2_518) (ec83087_7351_1g2_390 ec83087_7351_1g2_21 ec83087_7351_1g2_234 (nat_lit 1280) (ec83087_7351_1g2_384 ec83087_7351_1g2_71 ec83087_7351_1g2_21 ec83087_7351_1g2_306 ec83087_7351_1g2_382)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 1382920) ec83087_7351_1g2_64 ec83087_7351_1g2_307 (Nat.add ec83087_7351_1g2_302 ec83087_7351_1g2_299) ec83087_7351_1g2_88 ec83087_7351_1g2_52 (Nat.mul (nat_lit 20493) ec83087_7351_1g2_108) (Nat.mul (nat_lit 1280) ec83087_7351_1g2_174) (ec83087_7351_1g2_349 ec83087_7351_1g2_46 ec83087_7351_1g2_108 (nat_lit 20493) (ec83087_7351_1g2_334 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_7351_1g2_498)) (ec83087_7351_1g2_351 ec83087_7351_1g2_21 ec83087_7351_1g2_174 (nat_lit 1280) (ec83087_7351_1g2_333 ec83087_7351_1g2_9 ec83087_7351_1g2_21 ec83087_7351_1g2_163 ec83087_7351_1g2_485)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_330 ec83087_7351_1g2_302 ec83087_7351_1g2_299 Bool.true Bool.false (ec83087_7351_1g2_354 ec83087_7351_1g2_280 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_330 ec83087_7351_1g2_88 ec83087_7351_1g2_51 ec83087_7351_1g2_149 ec83087_7351_1g2_230 (ec83087_7351_1g2_351 ec83087_7351_1g2_46 ec83087_7351_1g2_134 (nat_lit 20493) (ec83087_7351_1g2_333 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920)) ec83087_7351_1g2_498)) (ec83087_7351_1g2_349 ec83087_7351_1g2_25 ec83087_7351_1g2_202 (nat_lit 12800) (ec83087_7351_1g2_334 ec83087_7351_1g2_35 ec83087_7351_1g2_25 ec83087_7351_1g2_247 ec83087_7351_1g2_332)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 503944) ec83087_7351_1g2_67 ec83087_7351_1g2_374 (Nat.add ec83087_7351_1g2_286 ec83087_7351_1g2_310) ec83087_7351_1g2_88 ec83087_7351_1g2_51 (Nat.mul (nat_lit 20493) ec83087_7351_1g2_101) (Nat.mul (nat_lit 12800) ec83087_7351_1g2_189) (ec83087_7351_1g2_417 ec83087_7351_1g2_46 ec83087_7351_1g2_101 (nat_lit 20493) (ec83087_7351_1g2_404 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_7351_1g2_507)) (ec83087_7351_1g2_414 ec83087_7351_1g2_25 ec83087_7351_1g2_189 (nat_lit 12800) (ec83087_7351_1g2_397 ec83087_7351_1g2_31 ec83087_7351_1g2_25 ec83087_7351_1g2_321 ec83087_7351_1g2_395)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_405 ec83087_7351_1g2_286 ec83087_7351_1g2_310 Bool.true Bool.false (ec83087_7351_1g2_408 ec83087_7351_1g2_268 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_405 ec83087_7351_1g2_95 ec83087_7351_1g2_252 ec83087_7351_1g2_152 ec83087_7351_1g2_197 (ec83087_7351_1g2_414 ec83087_7351_1g2_46 ec83087_7351_1g2_116 (nat_lit 69) (ec83087_7351_1g2_397 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec83087_7351_1g2_507)) (ec83087_7351_1g2_417 ec83087_7351_1g2_249 ec83087_7351_1g2_145 (nat_lit 100) (ec83087_7351_1g2_404 ec83087_7351_1g2_10 ec83087_7351_1g2_249 ec83087_7351_1g2_155 ec83087_7351_1g2_492)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1)) (ec83087_7351_1g2_408 ec83087_7351_1g2_297 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 ec83087_7351_1g2_405 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g2_249) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g2_25) ec83087_7351_1g2_207 ec83087_7351_1g2_229 (ec83087_7351_1g2_414 ec83087_7351_1g2_249 ec83087_7351_1g2_178 (nat_lit 594) (ec83087_7351_1g2_397 ec83087_7351_1g2_10 ec83087_7351_1g2_249 ec83087_7351_1g2_155 ec83087_7351_1g2_492)) (ec83087_7351_1g2_417 ec83087_7351_1g2_25 ec83087_7351_1g2_190 (nat_lit 256) (ec83087_7351_1g2_404 ec83087_7351_1g2_31 ec83087_7351_1g2_25 ec83087_7351_1g2_321 ec83087_7351_1g2_395)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1)))))) (ec83087_7351_1g2_354 ec83087_7351_1g2_282 Bool.false (nat_lit 12799) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_330 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g2_25) ec83087_7351_1g2_21 ec83087_7351_1g2_226 ec83087_7351_1g2_169 (ec83087_7351_1g2_351 ec83087_7351_1g2_25 ec83087_7351_1g2_204 (nat_lit 10) (ec83087_7351_1g2_333 ec83087_7351_1g2_35 ec83087_7351_1g2_25 ec83087_7351_1g2_247 ec83087_7351_1g2_332)) (ec83087_7351_1g2_334 ec83087_7351_1g2_9 ec83087_7351_1g2_21 ec83087_7351_1g2_163 ec83087_7351_1g2_485) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel))))))))) (ec83087_7351_1g2_391 ec83087_7351_1g2_376 Bool.false (nat_lit 127999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g2_47 ec83087_7351_1g2_21) ec83087_7351_1g2_24 ec83087_7351_1g2_316 ec83087_7351_1g2_211 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 ec83087_7351_1g2_385 ec83087_7351_1g2_47 ec83087_7351_1g2_21 ec83087_7351_1g2_236 ec83087_7351_1g2_233 (ec83087_7351_1g2_389 ec83087_7351_1g2_23 ec83087_7351_1g2_223 (nat_lit 10) (ec83087_7351_1g2_386 ec83087_7351_1g2_38 ec83087_7351_1g2_23 ec83087_7351_1g2_245 ec83087_7351_1g2_490)) (ec83087_7351_1g2_386 ec83087_7351_1g2_71 ec83087_7351_1g2_21 ec83087_7351_1g2_306 ec83087_7351_1g2_382)) (ec83087_7351_1g2_384 ec83087_7351_1g2_14 ec83087_7351_1g2_24 ec83087_7351_1g2_180 ec83087_7351_1g2_505) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel))))))

private theorem ec83087_7351_1g2_522 :
    @LT.lt Real Real.instLT ec83087_7351_1g2_127 ec83087_7351_1g2_329 :=
  ec83087_7351_1g2_109 ec83087_7351_1g2_435 (Nat.add ec83087_7351_1g2_277 ec83087_7351_1g2_292) ec83087_7351_1g2_127 ec83087_7351_1g2_329 ec83087_7351_1g2_171 ec83087_7351_1g2_193 (ec83087_7351_1g2_445 ec83087_7351_1g2_46 ec83087_7351_1g2_118 (nat_lit 7) (ec83087_7351_1g2_444 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec83087_7351_1g2_516)) (ec83087_7351_1g2_445 ec83087_7351_1g2_325 ec83087_7351_1g2_139 (nat_lit 5) (ec83087_7351_1g2_444 ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 ec83087_7351_1g2_501)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_443 ec83087_7351_1g2_277 ec83087_7351_1g2_292 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_443 ec83087_7351_1g2_127 ec83087_7351_1g2_53 ec83087_7351_1g2_138 ec83087_7351_1g2_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 ec83087_7351_1g2_443 ec83087_7351_1g2_96 ec83087_7351_1g2_138 (ec83087_7351_1g2_449 ec83087_7351_1g2_46 ec83087_7351_1g2_99 (nat_lit 7) (ec83087_7351_1g2_439 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec83087_7351_1g2_516))) (ec83087_7351_1g2_449 ec83087_7351_1g2_20 ec83087_7351_1g2_203 (nat_lit 5) (ec83087_7351_1g2_439 ec83087_7351_1g2_43 ec83087_7351_1g2_20 ec83087_7351_1g2_381 ec83087_7351_1g2_441)) (ec83087_7351_1g2_109 ec83087_7351_1g2_308 (Nat.add ec83087_7351_1g2_283 ec83087_7351_1g2_294) ec83087_7351_1g2_127 ec83087_7351_1g2_53 ec83087_7351_1g2_171 ec83087_7351_1g2_193 (ec83087_7351_1g2_347 ec83087_7351_1g2_46 ec83087_7351_1g2_118 (nat_lit 7) (ec83087_7351_1g2_346 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec83087_7351_1g2_496)) (ec83087_7351_1g2_347 ec83087_7351_1g2_20 ec83087_7351_1g2_139 (nat_lit 5) (ec83087_7351_1g2_346 ec83087_7351_1g2_7 ec83087_7351_1g2_20 ec83087_7351_1g2_175 ec83087_7351_1g2_486)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_340 ec83087_7351_1g2_283 ec83087_7351_1g2_294 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_340 ec83087_7351_1g2_56 ec83087_7351_1g2_96 ec83087_7351_1g2_228 ec83087_7351_1g2_138 (ec83087_7351_1g2_347 ec83087_7351_1g2_22 ec83087_7351_1g2_196 (nat_lit 5) (ec83087_7351_1g2_346 ec83087_7351_1g2_43 ec83087_7351_1g2_22 ec83087_7351_1g2_246 ec83087_7351_1g2_338)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_340 ec83087_7351_1g2_46 ec83087_7351_1g2_99 (nat_lit 7) (ec83087_7351_1g2_331 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) ec83087_7351_1g2_496)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 176) ec83087_7351_1g2_74 ec83087_7351_1g2_305 (Nat.add ec83087_7351_1g2_289 ec83087_7351_1g2_304) ec83087_7351_1g2_56 ec83087_7351_1g2_96 (Nat.mul (nat_lit 5) ec83087_7351_1g2_209) (Nat.mul (nat_lit 7) ec83087_7351_1g2_106) (ec83087_7351_1g2_353 ec83087_7351_1g2_22 ec83087_7351_1g2_209 (nat_lit 5) (ec83087_7351_1g2_345 ec83087_7351_1g2_29 ec83087_7351_1g2_22 ec83087_7351_1g2_244 ec83087_7351_1g2_336)) (ec83087_7351_1g2_355 ec83087_7351_1g2_46 ec83087_7351_1g2_106 (nat_lit 7) (ec83087_7351_1g2_337 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176)) ec83087_7351_1g2_497)) (nat_lit 1) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_335 ec83087_7351_1g2_289 ec83087_7351_1g2_304 Bool.true Bool.false (ec83087_7351_1g2_348 ec83087_7351_1g2_269 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_335 ec83087_7351_1g2_47 ec83087_7351_1g2_96 ec83087_7351_1g2_188 ec83087_7351_1g2_154 (ec83087_7351_1g2_355 ec83087_7351_1g2_23 ec83087_7351_1g2_177 (nat_lit 10) (ec83087_7351_1g2_337 ec83087_7351_1g2_2 ec83087_7351_1g2_23 ec83087_7351_1g2_161 ec83087_7351_1g2_487)) (ec83087_7351_1g2_353 ec83087_7351_1g2_46 ec83087_7351_1g2_126 (nat_lit 7) (ec83087_7351_1g2_345 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 176)) ec83087_7351_1g2_497)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 108) ec83087_7351_1g2_75 ec83087_7351_1g2_375 (Nat.add ec83087_7351_1g2_259 ec83087_7351_1g2_293) ec83087_7351_1g2_47 ec83087_7351_1g2_96 (Nat.mul (nat_lit 10) ec83087_7351_1g2_205) (Nat.mul (nat_lit 7) ec83087_7351_1g2_120) (ec83087_7351_1g2_409 ec83087_7351_1g2_23 ec83087_7351_1g2_205 (nat_lit 10) (ec83087_7351_1g2_396 ec83087_7351_1g2_36 ec83087_7351_1g2_23 ec83087_7351_1g2_323 ec83087_7351_1g2_407)) (ec83087_7351_1g2_416 ec83087_7351_1g2_46 ec83087_7351_1g2_120 (nat_lit 7) (ec83087_7351_1g2_394 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec83087_7351_1g2_506)) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_406 ec83087_7351_1g2_259 ec83087_7351_1g2_293 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_406 ec83087_7351_1g2_254 ec83087_7351_1g2_96 ec83087_7351_1g2_187 ec83087_7351_1g2_142 (ec83087_7351_1g2_416 ec83087_7351_1g2_249 ec83087_7351_1g2_179 (nat_lit 10) (ec83087_7351_1g2_394 ec83087_7351_1g2_0 ec83087_7351_1g2_249 ec83087_7351_1g2_170 ec83087_7351_1g2_491)) (ec83087_7351_1g2_409 ec83087_7351_1g2_46 ec83087_7351_1g2_121 (nat_lit 7) (ec83087_7351_1g2_396 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) ec83087_7351_1g2_506)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 680) ec83087_7351_1g2_27 ec83087_7351_1g2_324 (Nat.add ec83087_7351_1g2_140 ec83087_7351_1g2_117) ec83087_7351_1g2_254 ec83087_7351_1g2_96 (Nat.mul (nat_lit 10) ec83087_7351_1g2_131) (Nat.mul (nat_lit 7) ec83087_7351_1g2_58) (ec83087_7351_1g2_370 ec83087_7351_1g2_249 ec83087_7351_1g2_131 (nat_lit 10) (ec83087_7351_1g2_359 ec83087_7351_1g2_16 ec83087_7351_1g2_249 ec83087_7351_1g2_153 ec83087_7351_1g2_362)) (ec83087_7351_1g2_368 ec83087_7351_1g2_46 ec83087_7351_1g2_58 (nat_lit 7) (ec83087_7351_1g2_363 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_7351_1g2_489)) (nat_lit 9) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_358 ec83087_7351_1g2_252 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec83087_7351_1g2_46) ec83087_7351_1g2_140 ec83087_7351_1g2_117 (ec83087_7351_1g2_368 ec83087_7351_1g2_249 ec83087_7351_1g2_122 (nat_lit 100) (ec83087_7351_1g2_363 ec83087_7351_1g2_16 ec83087_7351_1g2_249 ec83087_7351_1g2_153 ec83087_7351_1g2_362)) (ec83087_7351_1g2_370 ec83087_7351_1g2_46 ec83087_7351_1g2_68 (nat_lit 70) (ec83087_7351_1g2_359 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680)) ec83087_7351_1g2_489)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.2))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_406 ec83087_7351_1g2_264 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 ec83087_7351_1g2_406 ec83087_7351_1g2_23 ec83087_7351_1g2_249 ec83087_7351_1g2_199 ec83087_7351_1g2_158 (ec83087_7351_1g2_394 ec83087_7351_1g2_36 ec83087_7351_1g2_23 ec83087_7351_1g2_323 ec83087_7351_1g2_407) (ec83087_7351_1g2_396 ec83087_7351_1g2_0 ec83087_7351_1g2_249 ec83087_7351_1g2_170 ec83087_7351_1g2_491) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false))))))) (ec83087_7351_1g2_348 ec83087_7351_1g2_278 Bool.false (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 ec83087_7351_1g2_335 ec83087_7351_1g2_22 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec83087_7351_1g2_23) ec83087_7351_1g2_206 ec83087_7351_1g2_201 (ec83087_7351_1g2_337 ec83087_7351_1g2_29 ec83087_7351_1g2_22 ec83087_7351_1g2_244 ec83087_7351_1g2_336) (ec83087_7351_1g2_353 ec83087_7351_1g2_23 ec83087_7351_1g2_150 (nat_lit 2) (ec83087_7351_1g2_345 ec83087_7351_1g2_2 ec83087_7351_1g2_23 ec83087_7351_1g2_161 ec83087_7351_1g2_487)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 4) (nat_lit 2) (nat_lit 2) ((by decide +kernel)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_340 ec83087_7351_1g2_261 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_340 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g2_22) ec83087_7351_1g2_20 ec83087_7351_1g2_203 ec83087_7351_1g2_147 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 ec83087_7351_1g2_340 ec83087_7351_1g2_22 ec83087_7351_1g2_203 (ec83087_7351_1g2_331 ec83087_7351_1g2_43 ec83087_7351_1g2_22 ec83087_7351_1g2_246 ec83087_7351_1g2_338)) (ec83087_7351_1g2_331 ec83087_7351_1g2_7 ec83087_7351_1g2_20 ec83087_7351_1g2_175 ec83087_7351_1g2_486) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kinv_q842 Bool.false (nat_lit 4))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_443 ec83087_7351_1g2_272 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_443 ec83087_7351_1g2_20 ec83087_7351_1g2_325 ec83087_7351_1g2_196 ec83087_7351_1g2_147 (ec83087_7351_1g2_444 ec83087_7351_1g2_43 ec83087_7351_1g2_20 ec83087_7351_1g2_381 ec83087_7351_1g2_441) (ec83087_7351_1g2_439 ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 ec83087_7351_1g2_501) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_7351_1g2_314 Bool.false (nat_lit 1) (nat_lit 4) ec83087_7351_1g2_434))))

private theorem ec83087_7351_1g2_523 :
    @LT.lt Real Real.instLT ec83087_7351_1g2_86 ec83087_7351_1g2_48 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 17874000) ec83087_7351_1g2_102 ec83087_7351_1g2_357 (Nat.add ec83087_7351_1g2_313 ec83087_7351_1g2_468) ec83087_7351_1g2_86 ec83087_7351_1g2_48 (Nat.mul (nat_lit 5865) ec83087_7351_1g2_151) (Nat.mul (nat_lit 256) ec83087_7351_1g2_192) (ec83087_7351_1g2_390 ec83087_7351_1g2_46 ec83087_7351_1g2_151 (nat_lit 5865) (ec83087_7351_1g2_384 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000)) ec83087_7351_1g2_512)) (ec83087_7351_1g2_389 ec83087_7351_1g2_24 ec83087_7351_1g2_192 (nat_lit 256) (ec83087_7351_1g2_386 ec83087_7351_1g2_14 ec83087_7351_1g2_24 ec83087_7351_1g2_180 ec83087_7351_1g2_505)) (nat_lit 499) ((by decide +kernel)) ec83087_7351_1g2_521

private theorem ec83087_7351_1g2_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_480 p) (Nat.add ec83087_7351_1g2_138 ec83087_7351_1g2_218) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_483 p ec83087_7351_1g2_127 ec83087_7351_1g2_329 ec83087_7351_1g2_138 ec83087_7351_1g2_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7351_1g2_480 p) ec83087_7351_1g2_96 ec83087_7351_1g2_138 (ec83087_7351_1g2_484 p ec83087_7351_1g2_46 ec83087_7351_1g2_99 (nat_lit 7) (ec83087_7351_1g2_477 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_520 p)))) (ec83087_7351_1g2_484 p ec83087_7351_1g2_325 ec83087_7351_1g2_147 (nat_lit 5) (ec83087_7351_1g2_477 p ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 (ec83087_7351_1g2_513 p))) ec83087_7351_1g2_522

private theorem ec83087_7351_1g2_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_480 p) ec83087_7351_1g2_295 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_480 p) (Nat.add ec83087_7351_1g2_262 ec83087_7351_1g2_295) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_480 p) ec83087_7351_1g2_262 ec83087_7351_1g2_295 Bool.true Bool.true (ec83087_7351_1g2_524 p)

private theorem ec83087_7351_1g2_526 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_446 (Nat.add ec83087_7351_1g2_144 ec83087_7351_1g2_215) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_446 ec83087_7351_1g2_86 ec83087_7351_1g2_48 ec83087_7351_1g2_144 ec83087_7351_1g2_215 (ec83087_7351_1g2_452 ec83087_7351_1g2_46 ec83087_7351_1g2_103 (nat_lit 5865) (ec83087_7351_1g2_447 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_7351_1g2_511)) (ec83087_7351_1g2_453 ec83087_7351_1g2_24 ec83087_7351_1g2_159 (nat_lit 256) (ec83087_7351_1g2_451 ec83087_7351_1g2_17 ec83087_7351_1g2_24 ec83087_7351_1g2_181 ec83087_7351_1g2_502)) ec83087_7351_1g2_523

private theorem ec83087_7351_1g2_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_446 ec83087_7351_1g2_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_446 (Nat.add ec83087_7351_1g2_267 ec83087_7351_1g2_287) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_446 ec83087_7351_1g2_267 ec83087_7351_1g2_287 Bool.true Bool.false ec83087_7351_1g2_526

private theorem ec83087_7351_1g2_528 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec83087_7351_1g2_446 (Nat.add ec83087_7351_1g2_267 ec83087_7351_1g2_287) (Bool.or Bool.true Bool.false) :=
  ec83087_7351_1g2_527 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_446 ec83087_7351_1g2_265 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_446 ec83087_7351_1g2_24 ec83087_7351_1g2_328 ec83087_7351_1g2_157 ec83087_7351_1g2_198 (ec83087_7351_1g2_447 ec83087_7351_1g2_17 ec83087_7351_1g2_24 ec83087_7351_1g2_181 ec83087_7351_1g2_502) (ec83087_7351_1g2_451 ec83087_7351_1g2_42 ec83087_7351_1g2_328 ec83087_7351_1g2_242 ec83087_7351_1g2_450) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_7351_1g2_319 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_7351_1g2_296)))

private theorem ec83087_7351_1g2_529 :
    @LT.lt Real Real.instLT ec83087_7351_1g2_86 ec83087_7351_1g2_339 :=
  ec83087_7351_1g2_119 ec83087_7351_1g2_436 (Nat.add ec83087_7351_1g2_267 ec83087_7351_1g2_287) ec83087_7351_1g2_86 ec83087_7351_1g2_339 ec83087_7351_1g2_168 (Nat.mul (nat_lit 256) ec83087_7351_1g2_212) (ec83087_7351_1g2_453 ec83087_7351_1g2_46 ec83087_7351_1g2_112 (nat_lit 5865) (ec83087_7351_1g2_451 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) ec83087_7351_1g2_511)) (ec83087_7351_1g2_452 ec83087_7351_1g2_328 ec83087_7351_1g2_212 (nat_lit 256) (ec83087_7351_1g2_447 ec83087_7351_1g2_42 ec83087_7351_1g2_328 ec83087_7351_1g2_242 ec83087_7351_1g2_450)) (nat_lit 0) ((by decide +kernel)) ec83087_7351_1g2_528

private theorem ec83087_7351_1g2_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_457 p) (Nat.add ec83087_7351_1g2_144 ec83087_7351_1g2_231) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_457 p) ec83087_7351_1g2_86 ec83087_7351_1g2_339 ec83087_7351_1g2_144 ec83087_7351_1g2_231 (ec83087_7351_1g2_459 p ec83087_7351_1g2_46 ec83087_7351_1g2_103 (nat_lit 5865) (ec83087_7351_1g2_458 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_7351_1g2_514 p))) (ec83087_7351_1g2_460 p ec83087_7351_1g2_328 ec83087_7351_1g2_198 (nat_lit 256) (ec83087_7351_1g2_454 p ec83087_7351_1g2_42 ec83087_7351_1g2_328 (ec83087_7351_1g2_256 p) (ec83087_7351_1g2_455 p))) ec83087_7351_1g2_529

private theorem ec83087_7351_1g2_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_457 p) ec83087_7351_1g2_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_457 p) (Nat.add ec83087_7351_1g2_284 ec83087_7351_1g2_291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_457 p) ec83087_7351_1g2_284 ec83087_7351_1g2_291 Bool.true Bool.false (ec83087_7351_1g2_530 p)

private theorem ec83087_7351_1g2_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_457 p) (Nat.add ec83087_7351_1g2_284 ec83087_7351_1g2_291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_531 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_457 p) ec83087_7351_1g2_258 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_7351_1g2_457 p) ec83087_7351_1g2_328 (ec83087_7351_1g2_73 p) ec83087_7351_1g2_212 ec83087_7351_1g2_159 (ec83087_7351_1g2_458 p ec83087_7351_1g2_42 ec83087_7351_1g2_328 (ec83087_7351_1g2_256 p) (ec83087_7351_1g2_455 p)) (ec83087_7351_1g2_454 p ec83087_7351_1g2_17 (ec83087_7351_1g2_73 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_503 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_7351_1g2_319 (ec83087_7351_1g2_33 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_7351_1g2_34 ec83087_7351_1g2_379 (Nat.add ec83087_7351_1g2_182 ec83087_7351_1g2_238) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g2_319 (nat_lit 0) (ec83087_7351_1g2_54 ec83087_7351_1g2_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_7351_1g2_424) (ec83087_7351_1g2_426 ec83087_7351_1g2_3 ec83087_7351_1g2_319 ec83087_7351_1g2_173 ec83087_7351_1g2_420) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_424 ec83087_7351_1g2_182 ec83087_7351_1g2_238 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g2_424 ec83087_7351_1g2_100 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_424 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g2_46 (nat_lit 0) ec83087_7351_1g2_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_7351_1g2_424) (ec83087_7351_1g2_425 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g2_499) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_424 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_7351_1g2_46) ec83087_7351_1g2_319 ec83087_7351_1g2_115 ec83087_7351_1g2_105 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g2_424 ec83087_7351_1g2_46 ec83087_7351_1g2_70 (nat_lit 10000000000) (ec83087_7351_1g2_426 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g2_499)) (ec83087_7351_1g2_425 ec83087_7351_1g2_3 ec83087_7351_1g2_319 ec83087_7351_1g2_173 ec83087_7351_1g2_420) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_7351_1g2_319 ec83087_7351_1g2_46 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_7351_1g2_296)))))))

private theorem ec83087_7351_1g2_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_7351_1g2_86 (ec83087_7351_1g2_133 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_119 (ec83087_7351_1g2_437 p) ec83087_7351_1g2_388 ec83087_7351_1g2_86 (ec83087_7351_1g2_133 p) ec83087_7351_1g2_168 ec83087_7351_1g2_219 (ec83087_7351_1g2_460 p ec83087_7351_1g2_46 ec83087_7351_1g2_112 (nat_lit 5865) (ec83087_7351_1g2_454 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_7351_1g2_514 p))) (ec83087_7351_1g2_459 p (ec83087_7351_1g2_73 p) ec83087_7351_1g2_157 (nat_lit 256) (ec83087_7351_1g2_458 p ec83087_7351_1g2_17 (ec83087_7351_1g2_73 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_503 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_7351_1g2_532 p)

private theorem ec83087_7351_1g2_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_356 p) (Nat.add ec83087_7351_1g2_144 ec83087_7351_1g2_231) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_356 p) ec83087_7351_1g2_86 (ec83087_7351_1g2_133 p) ec83087_7351_1g2_144 ec83087_7351_1g2_231 (ec83087_7351_1g2_366 p ec83087_7351_1g2_46 ec83087_7351_1g2_103 (nat_lit 5865) (ec83087_7351_1g2_365 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_7351_1g2_500 p))) (ec83087_7351_1g2_367 p (ec83087_7351_1g2_73 p) ec83087_7351_1g2_198 (nat_lit 256) (ec83087_7351_1g2_360 p ec83087_7351_1g2_42 (ec83087_7351_1g2_73 p) (ec83087_7351_1g2_248 p) (ec83087_7351_1g2_364 p))) (ec83087_7351_1g2_533 p)

private theorem ec83087_7351_1g2_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_356 p) ec83087_7351_1g2_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_356 p) (Nat.add ec83087_7351_1g2_284 ec83087_7351_1g2_291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_356 p) ec83087_7351_1g2_284 ec83087_7351_1g2_291 Bool.true Bool.false (ec83087_7351_1g2_534 p)

private theorem ec83087_7351_1g2_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_356 p) (Nat.add ec83087_7351_1g2_284 ec83087_7351_1g2_291) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_535 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_356 p) ec83087_7351_1g2_258 Bool.false (nat_lit 255) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7351_1g2_356 p) (ec83087_7351_1g2_73 p) (ec83087_7351_1g2_40 p) ec83087_7351_1g2_212 ec83087_7351_1g2_159 (ec83087_7351_1g2_365 p ec83087_7351_1g2_42 (ec83087_7351_1g2_73 p) (ec83087_7351_1g2_248 p) (ec83087_7351_1g2_364 p)) (ec83087_7351_1g2_360 p ec83087_7351_1g2_17 (ec83087_7351_1g2_40 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_488 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g2_13 p) (ec83087_7351_1g2_33 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.2.2.2.2.2.1)))

private theorem ec83087_7351_1g2_537 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT ec83087_7351_1g2_86 (ec83087_7351_1g2_61 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_119 (ec83087_7351_1g2_315 p) ec83087_7351_1g2_388 ec83087_7351_1g2_86 (ec83087_7351_1g2_61 p) ec83087_7351_1g2_168 ec83087_7351_1g2_219 (ec83087_7351_1g2_367 p ec83087_7351_1g2_46 ec83087_7351_1g2_112 (nat_lit 5865) (ec83087_7351_1g2_360 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508)) (ec83087_7351_1g2_500 p))) (ec83087_7351_1g2_366 p (ec83087_7351_1g2_40 p) ec83087_7351_1g2_157 (nat_lit 256) (ec83087_7351_1g2_365 p ec83087_7351_1g2_17 (ec83087_7351_1g2_40 p) ec83087_7351_1g2_181 (ec83087_7351_1g2_488 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_7351_1g2_536 p)

private theorem ec83087_7351_1g2_538 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.add ec83087_7351_1g2_141 ec83087_7351_1g2_227) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_431 p ec83087_7351_1g2_86 (ec83087_7351_1g2_61 p) ec83087_7351_1g2_141 ec83087_7351_1g2_227 (ec83087_7351_1g2_433 p ec83087_7351_1g2_46 ec83087_7351_1g2_125 (nat_lit 5865) (ec83087_7351_1g2_419 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 862060)) (ec83087_7351_1g2_509 p))) (ec83087_7351_1g2_430 p (ec83087_7351_1g2_40 p) ec83087_7351_1g2_214 (nat_lit 256) (ec83087_7351_1g2_422 p ec83087_7351_1g2_39 (ec83087_7351_1g2_40 p) (ec83087_7351_1g2_327 p) (ec83087_7351_1g2_421 p))) (ec83087_7351_1g2_537 p)

private theorem ec83087_7351_1g2_539 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.mul (Nat.succ (nat_lit 34)) ec83087_7351_1g2_279) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_432 p ec83087_7351_1g2_279 Bool.true (nat_lit 34) (ec83087_7351_1g2_538 p)

private theorem ec83087_7351_1g2_540 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) ec83087_7351_1g2_285 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g2_427 p) (Nat.add ec83087_7351_1g2_301 ec83087_7351_1g2_285) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g2_429 p ec83087_7351_1g2_301 ec83087_7351_1g2_285 Bool.true Bool.true (ec83087_7351_1g2_539 p)

private theorem ec83087_7351_1g2_541 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_7351_1g2_317 p) ec83087_7351_1g2_312) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_7351_1g2_317 p) ec83087_7351_1g2_312)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 862060) ec83087_7351_1g2_72 (ec83087_7351_1g2_377 p) (Nat.add ec83087_7351_1g2_428 ec83087_7351_1g2_371) (ec83087_7351_1g2_429 p ec83087_7351_1g2_428 ec83087_7351_1g2_371 Bool.true Bool.true (ec83087_7351_1g2_540 p (ec83087_7351_1g2_432 p ec83087_7351_1g2_273 Bool.true (nat_lit 255) (ec83087_7351_1g2_431 p (ec83087_7351_1g2_257 p) ec83087_7351_1g2_96 ec83087_7351_1g2_191 ec83087_7351_1g2_162 (ec83087_7351_1g2_433 p (ec83087_7351_1g2_250 p) ec83087_7351_1g2_148 (nat_lit 5) (ec83087_7351_1g2_419 p ec83087_7351_1g2_5 (ec83087_7351_1g2_250 p) ec83087_7351_1g2_176 (ec83087_7351_1g2_495 p))) (ec83087_7351_1g2_430 p ec83087_7351_1g2_46 ec83087_7351_1g2_113 (nat_lit 7) (ec83087_7351_1g2_515 p)) (ec83087_7351_1g2_109 (ec83087_7351_1g2_438 p) (ec83087_7351_1g2_275 ec83087_7351_1g2_290) (ec83087_7351_1g2_257 p) ec83087_7351_1g2_96 ec83087_7351_1g2_225 ec83087_7351_1g2_171 (ec83087_7351_1g2_466 p (ec83087_7351_1g2_250 p) ec83087_7351_1g2_203 (nat_lit 5) (ec83087_7351_1g2_465 p ec83087_7351_1g2_43 (ec83087_7351_1g2_250 p) (ec83087_7351_1g2_350 p) (ec83087_7351_1g2_464 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g2_461 p) ec83087_7351_1g2_46 ec83087_7351_1g2_118 (nat_lit 7) (ec83087_7351_1g2_463 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_517 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_461 p) ec83087_7351_1g2_262 ec83087_7351_1g2_290 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_461 p) ec83087_7351_1g2_127 (ec83087_7351_1g2_276 p) ec83087_7351_1g2_138 ec83087_7351_1g2_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7351_1g2_461 p) ec83087_7351_1g2_96 ec83087_7351_1g2_138 (ec83087_7351_1g2_466 p ec83087_7351_1g2_46 ec83087_7351_1g2_99 (nat_lit 7) (ec83087_7351_1g2_465 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_517 p)))) (ec83087_7351_1g2_466 p (ec83087_7351_1g2_270 p) ec83087_7351_1g2_147 (nat_lit 5) (ec83087_7351_1g2_465 p ec83087_7351_1g2_7 (ec83087_7351_1g2_270 p) ec83087_7351_1g2_175 (ec83087_7351_1g2_504 p))) (ec83087_7351_1g2_109 (ec83087_7351_1g2_467 p) (Nat.add ec83087_7351_1g2_298 ec83087_7351_1g2_274) ec83087_7351_1g2_127 (ec83087_7351_1g2_276 p) (Nat.mul (nat_lit 7) ec83087_7351_1g2_139) (Nat.mul (nat_lit 5) ec83087_7351_1g2_118) (ec83087_7351_1g2_475 p ec83087_7351_1g2_46 ec83087_7351_1g2_139 (nat_lit 7) (ec83087_7351_1g2_469 p ec83087_7351_1g2_7 ec83087_7351_1g2_46 (ec83087_7351_1g2_300 p) (ec83087_7351_1g2_510 p))) (ec83087_7351_1g2_475 p (ec83087_7351_1g2_270 p) ec83087_7351_1g2_118 (nat_lit 5) (ec83087_7351_1g2_469 p (nat_lit 1) (ec83087_7351_1g2_270 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_519 p))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g2_473 p) ec83087_7351_1g2_298 ec83087_7351_1g2_274 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g2_473 p) ec83087_7351_1g2_127 (ec83087_7351_1g2_344 p) ec83087_7351_1g2_216 ec83087_7351_1g2_225 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7351_1g2_473 p) ec83087_7351_1g2_96 ec83087_7351_1g2_216 (ec83087_7351_1g2_474 p ec83087_7351_1g2_46 ec83087_7351_1g2_147 (nat_lit 7) (ec83087_7351_1g2_470 p ec83087_7351_1g2_7 ec83087_7351_1g2_46 (ec83087_7351_1g2_300 p) (ec83087_7351_1g2_510 p)))) (ec83087_7351_1g2_474 p (ec83087_7351_1g2_326 p) ec83087_7351_1g2_203 (nat_lit 5) (ec83087_7351_1g2_470 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) (ec83087_7351_1g2_352 p) (ec83087_7351_1g2_471 p))) (ec83087_7351_1g2_109 (ec83087_7351_1g2_476 p) (ec83087_7351_1g2_275 ec83087_7351_1g2_295) ec83087_7351_1g2_127 (ec83087_7351_1g2_344 p) ec83087_7351_1g2_171 ec83087_7351_1g2_228 (ec83087_7351_1g2_482 p ec83087_7351_1g2_46 ec83087_7351_1g2_118 (nat_lit 7) (ec83087_7351_1g2_479 p (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_520 p))) (ec83087_7351_1g2_482 p (ec83087_7351_1g2_326 p) ec83087_7351_1g2_196 (nat_lit 5) (ec83087_7351_1g2_479 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) ec83087_7351_1g2_381 (ec83087_7351_1g2_478 p))) (nat_lit 0) ((by decide +kernel)) (ec83087_7351_1g2_525 p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_480 p) ec83087_7351_1g2_260 Bool.true (nat_lit 4) (ec83087_7351_1g2_483 p ec83087_7351_1g2_325 (ec83087_7351_1g2_326 p) ec83087_7351_1g2_139 ec83087_7351_1g2_203 (ec83087_7351_1g2_479 p ec83087_7351_1g2_7 ec83087_7351_1g2_325 ec83087_7351_1g2_175 (ec83087_7351_1g2_513 p)) (ec83087_7351_1g2_477 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) ec83087_7351_1g2_381 (ec83087_7351_1g2_478 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false ec83087_7351_1g2_314 (ec83087_7351_1g2_320 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_7351_1g2_317 p) ec83087_7351_1g2_312 h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 20) ec83087_7351_1g2_37 ec83087_7351_1g2_378 (Nat.add ec83087_7351_1g2_111 ec83087_7351_1g2_239) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g2_314 (nat_lit 0) (ec83087_7351_1g2_44 ec83087_7351_1g2_1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_7351_1g2_410) (ec83087_7351_1g2_418 ec83087_7351_1g2_1 ec83087_7351_1g2_314 ec83087_7351_1g2_146 ec83087_7351_1g2_415) (nat_lit 3) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g2_410 ec83087_7351_1g2_111 ec83087_7351_1g2_239 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g2_410 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g2_46 (nat_lit 0) ec83087_7351_1g2_63 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_7351_1g2_410) (ec83087_7351_1g2_411 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec83087_7351_1g2_494) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g2_410 ec83087_7351_1g2_46 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec83087_7351_1g2_314) ec83087_7351_1g2_66 ec83087_7351_1g2_143 (ec83087_7351_1g2_418 (nat_lit 1) ec83087_7351_1g2_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20)) ec83087_7351_1g2_494) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 ec83087_7351_1g2_410 ec83087_7351_1g2_314 ec83087_7351_1g2_135 (nat_lit 4) (ec83087_7351_1g2_411 ec83087_7351_1g2_1 ec83087_7351_1g2_314 ec83087_7351_1g2_146 ec83087_7351_1g2_415)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_7351_1g2_314 ec83087_7351_1g2_46 Bool.false (nat_lit 1) (nat_lit 3) ec83087_7351_1g2_434)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_473 p) ec83087_7351_1g2_255 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_7351_1g2_473 p) (ec83087_7351_1g2_326 p) (ec83087_7351_1g2_270 p) ec83087_7351_1g2_196 ec83087_7351_1g2_99 (ec83087_7351_1g2_469 p ec83087_7351_1g2_43 (ec83087_7351_1g2_326 p) (ec83087_7351_1g2_352 p) (ec83087_7351_1g2_471 p)) (ec83087_7351_1g2_470 p (nat_lit 1) (ec83087_7351_1g2_270 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68)) (ec83087_7351_1g2_519 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g2_320 p) (ec83087_7351_1g2_253 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7351_1g2_320 p) (ec83087_7351_1g2_253 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_7351_1g2_46 (ec83087_7351_1g2_253 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g2_461 p) ec83087_7351_1g2_271 Bool.false (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_7351_1g2_461 p) (ec83087_7351_1g2_270 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g2_250 p)) ec83087_7351_1g2_139 ec83087_7351_1g2_196 (ec83087_7351_1g2_463 p ec83087_7351_1g2_7 (ec83087_7351_1g2_270 p) ec83087_7351_1g2_175 (ec83087_7351_1g2_504 p)) (ec83087_7351_1g2_463 p ec83087_7351_1g2_43 (ec83087_7351_1g2_250 p) (ec83087_7351_1g2_350 p) (ec83087_7351_1g2_464 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7351_1g2_243 p)).1))))))) (ec83087_7351_1g2_429 p ec83087_7351_1g2_220 ec83087_7351_1g2_303 Bool.true Bool.false (ec83087_7351_1g2_432 p ec83087_7351_1g2_156 Bool.true (nat_lit 203482) (ec83087_7351_1g2_431 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g2_46 (nat_lit 0) ec83087_7351_1g2_113 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_7351_1g2_427 p)) (ec83087_7351_1g2_515 p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (ec83087_7351_1g2_432 p ec83087_7351_1g2_281 Bool.false (nat_lit 1279) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7351_1g2_427 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) (ec83087_7351_1g2_40 p)) (ec83087_7351_1g2_250 p) ec83087_7351_1g2_222 ec83087_7351_1g2_166 (ec83087_7351_1g2_433 p (ec83087_7351_1g2_40 p) ec83087_7351_1g2_217 (nat_lit 7) (ec83087_7351_1g2_419 p ec83087_7351_1g2_39 (ec83087_7351_1g2_40 p) (ec83087_7351_1g2_327 p) (ec83087_7351_1g2_421 p))) (ec83087_7351_1g2_422 p ec83087_7351_1g2_5 (ec83087_7351_1g2_250 p) ec83087_7351_1g2_176 (ec83087_7351_1g2_495 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g2_13 p) ec83087_7351_1g2_41 ((by decide +kernel))).2.2.1)))) ((by decide +kernel))

private theorem ec83087_7351_1g5_5 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p)) (And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2

private theorem ec83087_7351_1g5_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_5 p).1

private theorem ec83087_7351_1g5_10 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000))))) (And (@LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p))) (And (@LE.le Real Real.instLE (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (And (@Eq Real (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.T p)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)))) (And (@Eq Real (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))) (And (@Eq Nat (OAI.NumberTheory.ABC.Scale.n (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))) (@Eq Nat (OAI.NumberTheory.ABC.Effective.Params.Q p) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.k p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_5 p).2

private theorem ec83087_7351_1g5_13 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.ABC.Effective.Params.H p) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 1000) (instOfNatNat (nat_lit 1000)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_10 p).1

private theorem ec83087_7351_1g5_17 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec83087_7351_1g5_19 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.q p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_10 p).2.1

private theorem ec83087_7351_1g5_36 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_26 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g5_26 p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_26 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g5_26 p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g5_26 p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_26 p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_26 p) → @LE.le Real Real.instLE (ec83087_7351_1g5_26 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec83087_7351_1g5_26 p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g5_26 p)

private theorem ec83087_7351_1g5_53 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_28)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_28)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7351_1g5_28 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_28) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_17 p ec83087_7351_1g5_28 ((by decide +kernel))).2

private theorem ec83087_7351_1g5_54 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_7351_1g5_30)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_7351_1g5_30)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7351_1g5_30 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_7351_1g5_30) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_7351_1g5_30 ((by decide +kernel))).2

private theorem ec83087_7351_1g5_55 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_24)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_24)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7351_1g5_24 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7351_1g5_24) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_17 p ec83087_7351_1g5_24 ((by decide +kernel))).2

private theorem ec83087_7351_1g5_71 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_7351_1g5_62 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_62 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_62 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g5_62 p))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g5_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_7351_1g5_62 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_62 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7351_1g5_62 p))) (@LE.le Real Real.instLE (ec83087_7351_1g5_62 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_7351_1g5_62 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7351_1g5_62 p)

private theorem ec83087_7351_1g5_77 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7351_1g5_75 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7351_1g5_75 p))) (ec83087_7351_1g5_75 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7351_1g5_75 p)

private theorem ec83087_7351_1g5_79 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7351_1g5_76 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7351_1g5_76 p))) (ec83087_7351_1g5_76 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7351_1g5_76 p)

private theorem ec83087_7351_1g5_82 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7351_1g5_75 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_77 p).1

private theorem ec83087_7351_1g5_91 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_7351_1g5_61 ec83087_7351_1g5_25) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_7351_1g5_25) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_7351_1g5_25) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_7351_1g5_61 ec83087_7351_1g5_25 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_7351_1g5_103 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_95 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_95 p) → @LT.lt Real Real.instLT (ec83087_7351_1g5_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g5_95 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_20 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (ec83087_7351_1g5_95 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec83087_7351_1g5_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_95 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_95 p) → @LE.le Real Real.instLE (ec83087_7351_1g5_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_7351_1g5_95 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_20 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec83087_7351_1g5_95 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec83087_7351_1g5_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_95 p) → @LE.le Real Real.instLE (ec83087_7351_1g5_95 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7351_1g5_20 p) → @LE.le Real Real.instLE (ec83087_7351_1g5_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_20 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_95 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7351_1g5_20 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.false (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)

private theorem ec83087_7351_1g5_118 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g5_78 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_7351_1g5_82 p) (ec83087_7351_1g5_9 p)

private theorem ec83087_7351_1g5_131 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114

private theorem ec83087_7351_1g5_132 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114

private theorem ec83087_7351_1g5_133 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 ec83087_7351_1g5_21 ec83087_7351_1g5_114 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114

private theorem ec83087_7351_1g5_178 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_7351_1g5_96 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_7351_1g5_74 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7351_1g5_96 p) (ec83087_7351_1g5_74 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_7351_1g5_31 (ec83087_7351_1g5_74 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec83087_7351_1g5_203 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec83087_7351_1g5_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_54 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g5_65 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec83087_7351_1g5_55 p).1 (ec83087_7351_1g5_118 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_7351_1g5_65 p) (ec83087_7351_1g5_13 p)))

private theorem ec83087_7351_1g5_225 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 ec83087_7351_1g5_3 ec83087_7351_1g5_49 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 ec83087_7351_1g5_3 ec83087_7351_1g5_98 ec83087_7351_1g5_49 ec83087_7351_1g5_133

private theorem ec83087_7351_1g5_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec83087_7351_1g5_95 p) (ec83087_7351_1g5_20 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7351_1g5_103 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g5_74 p) (ec83087_7351_1g5_96 p) ((ec83087_7351_1g5_71 p).2.1 ((ec83087_7351_1g5_53 p).1 (ec83087_7351_1g5_118 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_7351_1g5_96 p) (ec83087_7351_1g5_74 p) (ec83087_7351_1g5_178 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7351_1g5_63 p) (ec83087_7351_1g5_20 p) (ec83087_7351_1g5_203 p) (ec83087_7351_1g5_19 p))

private theorem ec83087_7351_1g5_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3086643797786243249905316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3086643797786243249905316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3086643797786243249905316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)

private theorem ec83087_7351_1g5_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3086643797786243249905316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3086643797786243249905316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3086643797786243249905316) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)

private theorem ec83087_7351_1g5_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3086643797786243249905316) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3086643797786243249905316) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3086643797786243249905316) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)

private theorem ec83087_7351_1g5_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)

private theorem ec83087_7351_1g5_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7351_1g5_289 p)

private theorem ec83087_7351_1g5_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_110 (ec83087_7351_1g5_287 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_110 (ec83087_7351_1g5_72 p) (ec83087_7351_1g5_287 p) (ec83087_7351_1g5_293 p)

private theorem ec83087_7351_1g5_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_108 (ec83087_7351_1g5_286 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_108 (ec83087_7351_1g5_85 p) (ec83087_7351_1g5_286 p) (ec83087_7351_1g5_308 p)

private theorem ec83087_7351_1g5_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_106 (ec83087_7351_1g5_285 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_106 (ec83087_7351_1g5_39 p) (ec83087_7351_1g5_285 p) (ec83087_7351_1g5_309 p)

private theorem ec83087_7351_1g5_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_105 (ec83087_7351_1g5_282 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_105 (ec83087_7351_1g5_86 p) (ec83087_7351_1g5_282 p) (ec83087_7351_1g5_310 p)

private theorem ec83087_7351_1g5_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_86 p) ec83087_7351_1g5_181 → @Eq Real (ec83087_7351_1g5_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g5_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_187 ec83087_7351_1g5_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g5_39 p)) (ec83087_7351_1g5_86 p) ec83087_7351_1g5_187 ec83087_7351_1g5_181 (ec83087_7351_1g5_296 p (ec83087_7351_1g5_39 p) ec83087_7351_1g5_184 (nat_lit 10000) (ec83087_7351_1g5_292 p ec83087_7351_1g5_106 (ec83087_7351_1g5_39 p) (ec83087_7351_1g5_285 p) (ec83087_7351_1g5_309 p)))

private theorem ec83087_7351_1g5_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_86 p))) (Nat.mul (nat_lit 65536) ec83087_7351_1g5_180) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p (ec83087_7351_1g5_86 p) ec83087_7351_1g5_180 (nat_lit 65536) (ec83087_7351_1g5_292 p ec83087_7351_1g5_105 (ec83087_7351_1g5_86 p) (ec83087_7351_1g5_282 p) (ec83087_7351_1g5_310 p))

private theorem ec83087_7351_1g5_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_85 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_72 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_189 ec83087_7351_1g5_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_72 p)) (ec83087_7351_1g5_85 p) ec83087_7351_1g5_189 ec83087_7351_1g5_186 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_72 p) ec83087_7351_1g5_189 (ec83087_7351_1g5_290 p ec83087_7351_1g5_110 (ec83087_7351_1g5_72 p) (ec83087_7351_1g5_287 p) (ec83087_7351_1g5_293 p))) (ec83087_7351_1g5_290 p ec83087_7351_1g5_108 (ec83087_7351_1g5_85 p) (ec83087_7351_1g5_286 p) (ec83087_7351_1g5_308 p))

private theorem ec83087_7351_1g5_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_189 ec83087_7351_1g5_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_314 p (ec83087_7351_1g5_71 p).1

private theorem ec83087_7351_1g5_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_104 (ec83087_7351_1g5_83 p) (ec83087_7351_1g5_280 p) (ec83087_7351_1g5_311 p)

private theorem ec83087_7351_1g5_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_104) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_104 (ec83087_7351_1g5_83 p) (ec83087_7351_1g5_280 p) (ec83087_7351_1g5_311 p)

private theorem ec83087_7351_1g5_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_104 (ec83087_7351_1g5_280 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_104 (ec83087_7351_1g5_83 p) (ec83087_7351_1g5_280 p) (ec83087_7351_1g5_311 p)

private theorem ec83087_7351_1g5_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) ec83087_7351_1g5_202 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_86 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_185 ec83087_7351_1g5_202) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_302 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_86 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) ec83087_7351_1g5_185 ec83087_7351_1g5_202 (ec83087_7351_1g5_313 p)

private theorem ec83087_7351_1g5_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_83 p))) (Nat.mul (nat_lit 65536) ec83087_7351_1g5_174) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p (ec83087_7351_1g5_83 p) ec83087_7351_1g5_174 (nat_lit 65536) (ec83087_7351_1g5_316 p)

private theorem ec83087_7351_1g5_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_244) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_244 Bool.false (nat_lit 255) (ec83087_7351_1g5_315 p)

private theorem ec83087_7351_1g5_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_38 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_102 (ec83087_7351_1g5_38 p) (ec83087_7351_1g5_278 p) (ec83087_7351_1g5_318 p)

private theorem ec83087_7351_1g5_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_38 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_102 (ec83087_7351_1g5_38 p) (ec83087_7351_1g5_278 p) (ec83087_7351_1g5_318 p)

private theorem ec83087_7351_1g5_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_102 (ec83087_7351_1g5_278 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_102 (ec83087_7351_1g5_38 p) (ec83087_7351_1g5_278 p) (ec83087_7351_1g5_318 p)

private theorem ec83087_7351_1g5_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) ec83087_7351_1g5_198 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_182 ec83087_7351_1g5_198) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_302 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) ec83087_7351_1g5_182 ec83087_7351_1g5_198 (ec83087_7351_1g5_320 p)

private theorem ec83087_7351_1g5_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_38 p)) (Nat.mul (nat_lit 3) ec83087_7351_1g5_173) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_299 p (ec83087_7351_1g5_38 p) ec83087_7351_1g5_173 (nat_lit 3) (ec83087_7351_1g5_322 p)

private theorem ec83087_7351_1g5_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g5_38 p))) (Nat.mul (nat_lit 300) ec83087_7351_1g5_172) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p (ec83087_7351_1g5_38 p) ec83087_7351_1g5_172 (nat_lit 300) (ec83087_7351_1g5_323 p)

private theorem ec83087_7351_1g5_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_99 (ec83087_7351_1g5_277 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_99 (ec83087_7351_1g5_84 p) (ec83087_7351_1g5_277 p) (ec83087_7351_1g5_324 p)

private theorem ec83087_7351_1g5_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_99 (ec83087_7351_1g5_84 p) (ec83087_7351_1g5_277 p) (ec83087_7351_1g5_324 p)

private theorem ec83087_7351_1g5_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_99 (ec83087_7351_1g5_84 p) (ec83087_7351_1g5_277 p) (ec83087_7351_1g5_324 p)

private theorem ec83087_7351_1g5_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_83 p) ec83087_7351_1g5_175 → @Eq Real (ec83087_7351_1g5_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g5_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_177 ec83087_7351_1g5_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g5_38 p)) (ec83087_7351_1g5_83 p) ec83087_7351_1g5_177 ec83087_7351_1g5_175 (ec83087_7351_1g5_327 p)

private theorem ec83087_7351_1g5_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_38 p)) ec83087_7351_1g5_176 → @Eq Real (ec83087_7351_1g5_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_171 ec83087_7351_1g5_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_300 p (ec83087_7351_1g5_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_38 p)) ec83087_7351_1g5_171 ec83087_7351_1g5_176 (ec83087_7351_1g5_330 p)

private theorem ec83087_7351_1g5_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_100 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_97 (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_276 p) (ec83087_7351_1g5_328 p)

private theorem ec83087_7351_1g5_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_100 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_97) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_97 (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_276 p) (ec83087_7351_1g5_328 p)

private theorem ec83087_7351_1g5_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_97 (ec83087_7351_1g5_276 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_97 (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_276 p) (ec83087_7351_1g5_328 p)

private theorem ec83087_7351_1g5_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_42 p)) ec83087_7351_1g5_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p))) (Nat.add ec83087_7351_1g5_168 ec83087_7351_1g5_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_294 p (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p) ec83087_7351_1g5_168 ec83087_7351_1g5_165 (ec83087_7351_1g5_334 p)

private theorem ec83087_7351_1g5_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_109 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_94 (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_275 p) (ec83087_7351_1g5_335 p)

private theorem ec83087_7351_1g5_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_94 (ec83087_7351_1g5_275 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_94 (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_275 p) (ec83087_7351_1g5_335 p)

private theorem ec83087_7351_1g5_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_94 (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_275 p) (ec83087_7351_1g5_335 p)

private theorem ec83087_7351_1g5_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7351_1g5_39 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_187 ec83087_7351_1g5_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_312 p (ec83087_7351_1g5_290 p ec83087_7351_1g5_105 (ec83087_7351_1g5_86 p) (ec83087_7351_1g5_282 p) (ec83087_7351_1g5_310 p))

private theorem ec83087_7351_1g5_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_187 ec83087_7351_1g5_181) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_340 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7351_1g5_22 p) ec83087_7351_1g5_23 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g5_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_84 p) ec83087_7351_1g5_170 → @LT.lt Real Real.instLT (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_167 ec83087_7351_1g5_170) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_302 p (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_84 p) ec83087_7351_1g5_167 ec83087_7351_1g5_170 (ec83087_7351_1g5_337 p)

private theorem ec83087_7351_1g5_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_42 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_93 (ec83087_7351_1g5_42 p) (ec83087_7351_1g5_271 p) (ec83087_7351_1g5_338 p)

private theorem ec83087_7351_1g5_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_42 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_93 (ec83087_7351_1g5_42 p) (ec83087_7351_1g5_271 p) (ec83087_7351_1g5_338 p)

private theorem ec83087_7351_1g5_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_93 (ec83087_7351_1g5_271 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_93 (ec83087_7351_1g5_42 p) (ec83087_7351_1g5_271 p) (ec83087_7351_1g5_338 p)

private theorem ec83087_7351_1g5_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 48989470719)) ec83087_7351_1g5_242) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_242 Bool.false (nat_lit 48989470719) (ec83087_7351_1g5_341 p)

private theorem ec83087_7351_1g5_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_18 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_92 (ec83087_7351_1g5_18 p) (ec83087_7351_1g5_267 p) (ec83087_7351_1g5_345 p)

private theorem ec83087_7351_1g5_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_18 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_92 (ec83087_7351_1g5_18 p) (ec83087_7351_1g5_267 p) (ec83087_7351_1g5_345 p)

private theorem ec83087_7351_1g5_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_92 (ec83087_7351_1g5_267 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_92 (ec83087_7351_1g5_18 p) (ec83087_7351_1g5_267 p) (ec83087_7351_1g5_345 p)

private theorem ec83087_7351_1g5_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_18 p))) (Nat.mul (nat_lit 3) ec83087_7351_1g5_161) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p (ec83087_7351_1g5_18 p) ec83087_7351_1g5_161 (nat_lit 3) (ec83087_7351_1g5_347 p)

private theorem ec83087_7351_1g5_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_90 (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_265 p) (ec83087_7351_1g5_349 p)

private theorem ec83087_7351_1g5_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_90 (ec83087_7351_1g5_265 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_90 (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_265 p) (ec83087_7351_1g5_349 p)

private theorem ec83087_7351_1g5_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_67 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_90) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_90 (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_265 p) (ec83087_7351_1g5_349 p)

private theorem ec83087_7351_1g5_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_85 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_188 ec83087_7351_1g5_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (ec83087_7351_1g5_85 p) (ec83087_7351_1g5_100 p) ec83087_7351_1g5_188 ec83087_7351_1g5_169 (ec83087_7351_1g5_292 p ec83087_7351_1g5_108 (ec83087_7351_1g5_85 p) (ec83087_7351_1g5_286 p) (ec83087_7351_1g5_308 p)) (ec83087_7351_1g5_333 p)

private theorem ec83087_7351_1g5_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_188 ec83087_7351_1g5_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_354 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7351_1g5_96 p) (ec83087_7351_1g5_74 p) (ec83087_7351_1g5_178 p))

private theorem ec83087_7351_1g5_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_67 p) ec83087_7351_1g5_159 → @Eq Real (ec83087_7351_1g5_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_18 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_163 ec83087_7351_1g5_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_18 p)) (ec83087_7351_1g5_67 p) ec83087_7351_1g5_163 ec83087_7351_1g5_159 (ec83087_7351_1g5_350 p)

private theorem ec83087_7351_1g5_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_42 p) ec83087_7351_1g5_164 → @LE.le Real Real.instLE (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_158 ec83087_7351_1g5_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_297 p (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_42 p) ec83087_7351_1g5_158 ec83087_7351_1g5_164 (ec83087_7351_1g5_353 p)

private theorem ec83087_7351_1g5_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_16 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_88 (ec83087_7351_1g5_16 p) (ec83087_7351_1g5_261 p) (ec83087_7351_1g5_352 p)

private theorem ec83087_7351_1g5_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_88 (ec83087_7351_1g5_261 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_88 (ec83087_7351_1g5_16 p) (ec83087_7351_1g5_261 p) (ec83087_7351_1g5_352 p)

private theorem ec83087_7351_1g5_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_16 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_88 (ec83087_7351_1g5_16 p) (ec83087_7351_1g5_261 p) (ec83087_7351_1g5_352 p)

private theorem ec83087_7351_1g5_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_235) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_235 Bool.false (nat_lit 255) (ec83087_7351_1g5_355 p)

private theorem ec83087_7351_1g5_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_7351_1g5_16 p))) (Nat.mul (nat_lit 1000) ec83087_7351_1g5_154) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p (ec83087_7351_1g5_16 p) ec83087_7351_1g5_154 (nat_lit 1000) (ec83087_7351_1g5_360 p)

private theorem ec83087_7351_1g5_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g5_16 p)) (Nat.mul (nat_lit 80) ec83087_7351_1g5_155) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_299 p (ec83087_7351_1g5_16 p) ec83087_7351_1g5_155 (nat_lit 80) (ec83087_7351_1g5_358 p)

private theorem ec83087_7351_1g5_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_80 (ec83087_7351_1g5_257 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_80 (ec83087_7351_1g5_69 p) (ec83087_7351_1g5_257 p) (ec83087_7351_1g5_359 p)

private theorem ec83087_7351_1g5_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_80 (ec83087_7351_1g5_69 p) (ec83087_7351_1g5_257 p) (ec83087_7351_1g5_359 p)

private theorem ec83087_7351_1g5_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_80 (ec83087_7351_1g5_69 p) (ec83087_7351_1g5_257 p) (ec83087_7351_1g5_359 p)

private theorem ec83087_7351_1g5_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_239 ec83087_7351_1g5_245) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_239 ec83087_7351_1g5_245 Bool.false Bool.false (ec83087_7351_1g5_361 p)

private theorem ec83087_7351_1g5_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_83 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7351_1g5_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_177 ec83087_7351_1g5_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_331 p (ec83087_7351_1g5_317 p)

private theorem ec83087_7351_1g5_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_177 ec83087_7351_1g5_175) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_368 p (ec83087_7351_1g5_36 p ec83087_7351_1g5_27 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g5_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_69 p) ec83087_7351_1g5_152 → @Eq Real (ec83087_7351_1g5_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_7351_1g5_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_156 ec83087_7351_1g5_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_7351_1g5_16 p)) (ec83087_7351_1g5_69 p) ec83087_7351_1g5_156 ec83087_7351_1g5_152 (ec83087_7351_1g5_362 p)

private theorem ec83087_7351_1g5_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_18 p) ec83087_7351_1g5_160 → @Eq Real (ec83087_7351_1g5_18 p) (ec83087_7351_1g5_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_153 ec83087_7351_1g5_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (ec83087_7351_1g5_69 p) (ec83087_7351_1g5_18 p) ec83087_7351_1g5_153 ec83087_7351_1g5_160 (ec83087_7351_1g5_366 p)

private theorem ec83087_7351_1g5_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_68 (ec83087_7351_1g5_254 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_68 (ec83087_7351_1g5_75 p) (ec83087_7351_1g5_254 p) (ec83087_7351_1g5_364 p)

private theorem ec83087_7351_1g5_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_75 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_68 (ec83087_7351_1g5_75 p) (ec83087_7351_1g5_254 p) (ec83087_7351_1g5_364 p)

private theorem ec83087_7351_1g5_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_75 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_68 (ec83087_7351_1g5_75 p) (ec83087_7351_1g5_254 p) (ec83087_7351_1g5_364 p)

private theorem ec83087_7351_1g5_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 32105739531059199999)) ec83087_7351_1g5_237) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_237 Bool.false (nat_lit 32105739531059199999) (ec83087_7351_1g5_369 p)

private theorem ec83087_7351_1g5_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_43 ec83087_7351_1g5_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) (Nat.add ec83087_7351_1g5_151 ec83087_7351_1g5_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_298 p (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43 ec83087_7351_1g5_151 ec83087_7351_1g5_119 (ec83087_7351_1g5_373 p)

private theorem ec83087_7351_1g5_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_89 p) ec83087_7351_1g5_149 → @Eq Real (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_75 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_150 ec83087_7351_1g5_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (ec83087_7351_1g5_75 p) (ec83087_7351_1g5_89 p) ec83087_7351_1g5_150 ec83087_7351_1g5_149 (ec83087_7351_1g5_374 p)

private theorem ec83087_7351_1g5_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_66 (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_249 p) (ec83087_7351_1g5_372 p)

private theorem ec83087_7351_1g5_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_66 (ec83087_7351_1g5_249 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_66 (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_249 p) (ec83087_7351_1g5_372 p)

private theorem ec83087_7351_1g5_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_66) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_66 (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_249 p) (ec83087_7351_1g5_372 p)

private theorem ec83087_7351_1g5_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_243 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_240 ec83087_7351_1g5_243) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_240 ec83087_7351_1g5_243 Bool.false Bool.false (ec83087_7351_1g5_375 p)

private theorem ec83087_7351_1g5_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_16 p) ec83087_7351_1g5_155 → @LE.le Real Real.instLE (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_148 ec83087_7351_1g5_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_297 p (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_16 p) ec83087_7351_1g5_148 ec83087_7351_1g5_155 (ec83087_7351_1g5_378 p)

private theorem ec83087_7351_1g5_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_76 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_60 (ec83087_7351_1g5_76 p) (ec83087_7351_1g5_238 p) (ec83087_7351_1g5_379 p)

private theorem ec83087_7351_1g5_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_76 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_60) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_60 (ec83087_7351_1g5_76 p) (ec83087_7351_1g5_238 p) (ec83087_7351_1g5_379 p)

private theorem ec83087_7351_1g5_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_60 (ec83087_7351_1g5_238 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_60 (ec83087_7351_1g5_76 p) (ec83087_7351_1g5_238 p) (ec83087_7351_1g5_379 p)

private theorem ec83087_7351_1g5_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g5_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_190 ec83087_7351_1g5_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_300 p (ec83087_7351_1g5_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 80) (ec83087_7351_1g5_16 p)) ec83087_7351_1g5_190 ec83087_7351_1g5_157 (ec83087_7351_1g5_292 p ec83087_7351_1g5_110 (ec83087_7351_1g5_72 p) (ec83087_7351_1g5_287 p) (ec83087_7351_1g5_293 p)) (ec83087_7351_1g5_363 p)

private theorem ec83087_7351_1g5_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_190 ec83087_7351_1g5_157) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_386 p (ec83087_7351_1g5_53 p).2.1

private theorem ec83087_7351_1g5_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_84 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_38 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_171 ec83087_7351_1g5_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_332 p (ec83087_7351_1g5_326 p)

private theorem ec83087_7351_1g5_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_171 ec83087_7351_1g5_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_388 p (ec83087_7351_1g5_36 p ec83087_7351_1g5_30 ((by decide +kernel))).2.2.1

private theorem ec83087_7351_1g5_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_43 ec83087_7351_1g5_119 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) (Nat.add ec83087_7351_1g5_147 ec83087_7351_1g5_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_298 p (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43 ec83087_7351_1g5_147 ec83087_7351_1g5_119 (ec83087_7351_1g5_384 p)

private theorem ec83087_7351_1g5_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_87 p) ec83087_7351_1g5_143 → @Eq Real (ec83087_7351_1g5_87 p) (ec83087_7351_1g5_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_146 ec83087_7351_1g5_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (ec83087_7351_1g5_76 p) (ec83087_7351_1g5_87 p) ec83087_7351_1g5_146 ec83087_7351_1g5_143 (ec83087_7351_1g5_383 p)

private theorem ec83087_7351_1g5_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7351_1g5_87 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_58 (ec83087_7351_1g5_87 p) ec83087_7351_1g5_210 (ec83087_7351_1g5_385 p)

private theorem ec83087_7351_1g5_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_58 ec83087_7351_1g5_210 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_58 (ec83087_7351_1g5_87 p) ec83087_7351_1g5_210 (ec83087_7351_1g5_385 p)

private theorem ec83087_7351_1g5_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (ec83087_7351_1g5_87 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_58) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_58 (ec83087_7351_1g5_87 p) ec83087_7351_1g5_210 (ec83087_7351_1g5_385 p)

private theorem ec83087_7351_1g5_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_231) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_231 Bool.false (nat_lit 255) (ec83087_7351_1g5_387 p)

private theorem ec83087_7351_1g5_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_232) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_232 Bool.false (nat_lit 255) (ec83087_7351_1g5_389 p)

private theorem ec83087_7351_1g5_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_56 ec83087_7351_1g5_201 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_56 ec83087_7351_1g5_11 ec83087_7351_1g5_201 (ec83087_7351_1g5_393 p)

private theorem ec83087_7351_1g5_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_56 ec83087_7351_1g5_11 ec83087_7351_1g5_201 (ec83087_7351_1g5_393 p)

private theorem ec83087_7351_1g5_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_56) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_56 ec83087_7351_1g5_11 ec83087_7351_1g5_201 (ec83087_7351_1g5_393 p)

private theorem ec83087_7351_1g5_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_39 p) ec83087_7351_1g5_183 → @LE.le Real Real.instLE (ec83087_7351_1g5_87 p) (ec83087_7351_1g5_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_142 ec83087_7351_1g5_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_297 p (ec83087_7351_1g5_87 p) (ec83087_7351_1g5_39 p) ec83087_7351_1g5_142 ec83087_7351_1g5_183 (ec83087_7351_1g5_392 p)

private theorem ec83087_7351_1g5_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_256 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_233 ec83087_7351_1g5_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_233 ec83087_7351_1g5_256 Bool.false Bool.false (ec83087_7351_1g5_395 p)

private theorem ec83087_7351_1g5_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g5_11) (Nat.mul (nat_lit 256) ec83087_7351_1g5_140) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_299 p ec83087_7351_1g5_11 ec83087_7351_1g5_140 (nat_lit 256) (ec83087_7351_1g5_399 p)

private theorem ec83087_7351_1g5_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_11)) (Nat.mul (nat_lit 10) ec83087_7351_1g5_141) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p ec83087_7351_1g5_11 ec83087_7351_1g5_141 (nat_lit 10) (ec83087_7351_1g5_398 p)

private theorem ec83087_7351_1g5_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_50 ec83087_7351_1g5_14 ec83087_7351_1g5_191 (ec83087_7351_1g5_397 p)

private theorem ec83087_7351_1g5_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_50 ec83087_7351_1g5_191 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_50 ec83087_7351_1g5_14 ec83087_7351_1g5_191 (ec83087_7351_1g5_397 p)

private theorem ec83087_7351_1g5_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_50 ec83087_7351_1g5_14 ec83087_7351_1g5_191 (ec83087_7351_1g5_397 p)

private theorem ec83087_7351_1g5_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_7351_1g5_109 p) (ec83087_7351_1g5_84 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_167 ec83087_7351_1g5_170) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_342 p (ec83087_7351_1g5_329 p)

private theorem ec83087_7351_1g5_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_14 ec83087_7351_1g5_137 → @Eq Real ec83087_7351_1g5_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_144 ec83087_7351_1g5_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_11) ec83087_7351_1g5_14 ec83087_7351_1g5_144 ec83087_7351_1g5_137 (ec83087_7351_1g5_403 p)

private theorem ec83087_7351_1g5_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_47 ec83087_7351_1g5_15 ec83087_7351_1g5_179 (ec83087_7351_1g5_405 p)

private theorem ec83087_7351_1g5_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_47 ec83087_7351_1g5_15 ec83087_7351_1g5_179 (ec83087_7351_1g5_405 p)

private theorem ec83087_7351_1g5_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_47 ec83087_7351_1g5_179 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_47 ec83087_7351_1g5_15 ec83087_7351_1g5_179 (ec83087_7351_1g5_405 p)

private theorem ec83087_7351_1g5_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_15)) (Nat.mul (nat_lit 10) ec83087_7351_1g5_136) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p ec83087_7351_1g5_15 ec83087_7351_1g5_136 (nat_lit 10) (ec83087_7351_1g5_409 p)

private theorem ec83087_7351_1g5_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_41 ec83087_7351_1g5_12 ec83087_7351_1g5_162 (ec83087_7351_1g5_411 p)

private theorem ec83087_7351_1g5_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_41) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_41 ec83087_7351_1g5_12 ec83087_7351_1g5_162 (ec83087_7351_1g5_411 p)

private theorem ec83087_7351_1g5_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_41 ec83087_7351_1g5_162 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_41 ec83087_7351_1g5_12 ec83087_7351_1g5_162 (ec83087_7351_1g5_411 p)

private theorem ec83087_7351_1g5_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_29 ec83087_7351_1g5_70 ec83087_7351_1g5_117 (ec83087_7351_1g5_415 p)

private theorem ec83087_7351_1g5_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_70 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_29) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_29 ec83087_7351_1g5_70 ec83087_7351_1g5_117 (ec83087_7351_1g5_415 p)

private theorem ec83087_7351_1g5_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_29 ec83087_7351_1g5_117 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_29 ec83087_7351_1g5_70 ec83087_7351_1g5_117 (ec83087_7351_1g5_415 p)

private theorem ec83087_7351_1g5_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_14) ec83087_7351_1g5_139 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g5_34 ec83087_7351_1g5_14)) (Nat.add ec83087_7351_1g5_138 ec83087_7351_1g5_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_294 p ec83087_7351_1g5_34 ec83087_7351_1g5_14 ec83087_7351_1g5_138 ec83087_7351_1g5_139 (ec83087_7351_1g5_412 p)

private theorem ec83087_7351_1g5_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_101 ec83087_7351_1g5_121 → @Eq Real ec83087_7351_1g5_101 ec83087_7351_1g5_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_134 ec83087_7351_1g5_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p ec83087_7351_1g5_12 ec83087_7351_1g5_101 ec83087_7351_1g5_134 ec83087_7351_1g5_121 (ec83087_7351_1g5_414 p)

private theorem ec83087_7351_1g5_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p))) (Nat.add ec83087_7351_1g5_168 ec83087_7351_1g5_165) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_336 p (ec83087_7351_1g5_344 p)

private theorem ec83087_7351_1g5_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_101) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 ec83087_7351_1g5_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p ec83087_7351_1g5_4 ec83087_7351_1g5_101 ec83087_7351_1g5_48 (ec83087_7351_1g5_418 p)

private theorem ec83087_7351_1g5_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_101 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 ec83087_7351_1g5_4) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p ec83087_7351_1g5_4 ec83087_7351_1g5_101 ec83087_7351_1g5_48 (ec83087_7351_1g5_418 p)

private theorem ec83087_7351_1g5_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) ec83087_7351_1g5_4 ec83087_7351_1g5_48 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_291 p ec83087_7351_1g5_4 ec83087_7351_1g5_101 ec83087_7351_1g5_48 (ec83087_7351_1g5_418 p)

private theorem ec83087_7351_1g5_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g5_70)) (Nat.mul (nat_lit 594) ec83087_7351_1g5_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p ec83087_7351_1g5_70 ec83087_7351_1g5_125 (nat_lit 594) (ec83087_7351_1g5_416 p)

private theorem ec83087_7351_1g5_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g5_70) (Nat.mul (nat_lit 100) ec83087_7351_1g5_124) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_299 p ec83087_7351_1g5_70 ec83087_7351_1g5_124 (nat_lit 100) (ec83087_7351_1g5_417 p)

private theorem ec83087_7351_1g5_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_15 ec83087_7351_1g5_135 → @Eq Real ec83087_7351_1g5_15 ec83087_7351_1g5_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_125 ec83087_7351_1g5_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p ec83087_7351_1g5_70 ec83087_7351_1g5_15 ec83087_7351_1g5_125 ec83087_7351_1g5_135 (ec83087_7351_1g5_416 p)

private theorem ec83087_7351_1g5_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_239 ec83087_7351_1g5_245) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_367 p (ec83087_7351_1g5_321 p)

private theorem ec83087_7351_1g5_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_109 p) ec83087_7351_1g5_166 → @Eq Real (ec83087_7351_1g5_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_227 ec83087_7351_1g5_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p)) (ec83087_7351_1g5_109 p) ec83087_7351_1g5_227 ec83087_7351_1g5_166 (ec83087_7351_1g5_421 p)

private theorem ec83087_7351_1g5_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) ec83087_7351_1g5_31 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7351_1g5_111 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_290 p (nat_lit 1) ec83087_7351_1g5_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3086643797786243249905316)) (ec83087_7351_1g5_424 p)

private theorem ec83087_7351_1g5_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7351_1g5_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7351_1g5_111 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_292 p (nat_lit 1) ec83087_7351_1g5_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3086643797786243249905316)) (ec83087_7351_1g5_424 p)

private theorem ec83087_7351_1g5_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g5_11) ec83087_7351_1g5_145 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g5_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g5_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_127 ec83087_7351_1g5_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_297 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g5_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g5_11) ec83087_7351_1g5_127 ec83087_7351_1g5_145 (ec83087_7351_1g5_425 p)

private theorem ec83087_7351_1g5_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (ec83087_7351_1g5_38 p) ec83087_7351_1g5_173 → @LE.le Real Real.instLE ec83087_7351_1g5_101 (ec83087_7351_1g5_38 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_122 ec83087_7351_1g5_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_297 p ec83087_7351_1g5_101 (ec83087_7351_1g5_38 p) ec83087_7351_1g5_122 ec83087_7351_1g5_173 (ec83087_7351_1g5_422 p)

private theorem ec83087_7351_1g5_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7351_1g5_87 p) (ec83087_7351_1g5_39 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_142 ec83087_7351_1g5_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_400 p (ec83087_7351_1g5_290 p ec83087_7351_1g5_106 (ec83087_7351_1g5_39 p) (ec83087_7351_1g5_285 p) (ec83087_7351_1g5_309 p))

private theorem ec83087_7351_1g5_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_142 ec83087_7351_1g5_183) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_434 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7351_1g5_81 p) (ec83087_7351_1g5_22 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_7351_1g5_79 p).1)

private theorem ec83087_7351_1g5_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g5_31)) (Nat.mul (nat_lit 69) ec83087_7351_1g5_116) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_296 p ec83087_7351_1g5_31 ec83087_7351_1g5_116 (nat_lit 69) (ec83087_7351_1g5_431 p)

private theorem ec83087_7351_1g5_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7351_1g5_31) (Nat.mul (nat_lit 1048576) ec83087_7351_1g5_115) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_299 p ec83087_7351_1g5_31 ec83087_7351_1g5_115 (nat_lit 1048576) (ec83087_7351_1g5_430 p)

private theorem ec83087_7351_1g5_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 489894707199999)) ec83087_7351_1g5_222) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_222 Bool.false (nat_lit 489894707199999) (ec83087_7351_1g5_435 p)

private theorem ec83087_7351_1g5_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g5_31 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add (nat_lit 0) ec83087_7351_1g5_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_302 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g5_31 (nat_lit 0) ec83087_7351_1g5_115 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_7351_1g5_289 p)) (ec83087_7351_1g5_430 p)

private theorem ec83087_7351_1g5_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add (nat_lit 0) ec83087_7351_1g5_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_439 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_7351_1g5_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g5_70) ec83087_7351_1g5_129 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g5_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g5_70) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_123 ec83087_7351_1g5_129) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_302 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g5_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g5_70) ec83087_7351_1g5_123 ec83087_7351_1g5_129 (ec83087_7351_1g5_436 p)

private theorem ec83087_7351_1g5_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_215 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_226 ec83087_7351_1g5_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_226 ec83087_7351_1g5_215 Bool.false Bool.false (ec83087_7351_1g5_438 p)

private theorem ec83087_7351_1g5_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 220150560920229621250884)) ec83087_7351_1g5_120) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_120 Bool.true (nat_lit 220150560920229621250884) (ec83087_7351_1g5_440 p)

private theorem ec83087_7351_1g5_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7351_1g5_67 p) (ec83087_7351_1g5_42 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_158 ec83087_7351_1g5_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_357 p (ec83087_7351_1g5_343 p)

private theorem ec83087_7351_1g5_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_194 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_126 ec83087_7351_1g5_194) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_126 ec83087_7351_1g5_194 Bool.true Bool.true (ec83087_7351_1g5_443 p)

private theorem ec83087_7351_1g5_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_158 ec83087_7351_1g5_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_444 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7351_1g5_63 p) (ec83087_7351_1g5_20 p) (ec83087_7351_1g5_19 p) (ec83087_7351_1g5_203 p))

private theorem ec83087_7351_1g5_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_220) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_220 Bool.false (nat_lit 255) (ec83087_7351_1g5_446 p)

private theorem ec83087_7351_1g5_448 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_67 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec83087_7351_1g5_18 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_163 ec83087_7351_1g5_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_356 p (ec83087_7351_1g5_351 p)

private theorem ec83087_7351_1g5_449 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_163 ec83087_7351_1g5_159) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_448 p (ec83087_7351_1g5_54 p).2.1

private theorem ec83087_7351_1g5_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_252 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_224 ec83087_7351_1g5_252) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_224 ec83087_7351_1g5_252 Bool.false Bool.false (ec83087_7351_1g5_447 p)

private theorem ec83087_7351_1g5_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_221) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_221 Bool.false (nat_lit 255) (ec83087_7351_1g5_449 p)

private theorem ec83087_7351_1g5_452 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_18 p) (ec83087_7351_1g5_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_153 ec83087_7351_1g5_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_371 p (ec83087_7351_1g5_348 p)

private theorem ec83087_7351_1g5_453 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_153 ec83087_7351_1g5_160) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_452 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.H p) (ec83087_7351_1g5_65 p) (ec83087_7351_1g5_13 p))

private theorem ec83087_7351_1g5_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_234 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_223 ec83087_7351_1g5_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_223 ec83087_7351_1g5_234 Bool.false Bool.false (ec83087_7351_1g5_451 p)

private theorem ec83087_7351_1g5_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 767)) ec83087_7351_1g5_217) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_217 Bool.false (nat_lit 767) (ec83087_7351_1g5_453 p)

private theorem ec83087_7351_1g5_456 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_240 ec83087_7351_1g5_243) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_381 p (ec83087_7351_1g5_346 p)

private theorem ec83087_7351_1g5_457 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_255 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_219 ec83087_7351_1g5_255) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_219 ec83087_7351_1g5_255 Bool.false Bool.false (ec83087_7351_1g5_455 p)

private theorem ec83087_7351_1g5_458 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_264 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_263 ec83087_7351_1g5_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_263 ec83087_7351_1g5_264 Bool.false Bool.false (ec83087_7351_1g5_456 p)

private theorem ec83087_7351_1g5_459 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec83087_7351_1g5_16 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_156 ec83087_7351_1g5_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_370 p (ec83087_7351_1g5_365 p)

private theorem ec83087_7351_1g5_460 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_156 ec83087_7351_1g5_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_459 p (ec83087_7351_1g5_55 p).2.1

private theorem ec83087_7351_1g5_461 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec83087_7351_1g5_101 (ec83087_7351_1g5_38 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_122 ec83087_7351_1g5_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_433 p (ec83087_7351_1g5_322 p)

private theorem ec83087_7351_1g5_462 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 767)) ec83087_7351_1g5_216) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_216 Bool.false (nat_lit 767) (ec83087_7351_1g5_460 p)

private theorem ec83087_7351_1g5_463 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_122 ec83087_7351_1g5_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_461 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_7351_1g5_98 (ec83087_7351_1g5_26 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_7351_1g5_21 ec83087_7351_1g5_114 (Nat.add ec83087_7351_1g5_51 ec83087_7351_1g5_64) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g5_98 (nat_lit 0) (ec83087_7351_1g5_32 ec83087_7351_1g5_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_7351_1g5_128) (ec83087_7351_1g5_132 ec83087_7351_1g5_3 ec83087_7351_1g5_98 ec83087_7351_1g5_49 ec83087_7351_1g5_133) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7351_1g5_128 ec83087_7351_1g5_51 ec83087_7351_1g5_64 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7351_1g5_128 ec83087_7351_1g5_46 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7351_1g5_128 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7351_1g5_31 (nat_lit 0) ec83087_7351_1g5_40 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_7351_1g5_128) (ec83087_7351_1g5_131 (nat_lit 1) ec83087_7351_1g5_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g5_225) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7351_1g5_128 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_7351_1g5_31) ec83087_7351_1g5_98 ec83087_7351_1g5_44 ec83087_7351_1g5_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7351_1g5_128 ec83087_7351_1g5_31 ec83087_7351_1g5_37 (nat_lit 10000000000) (ec83087_7351_1g5_132 (nat_lit 1) ec83087_7351_1g5_31 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7351_1g5_225)) (ec83087_7351_1g5_131 ec83087_7351_1g5_3 ec83087_7351_1g5_98 ec83087_7351_1g5_49 ec83087_7351_1g5_133) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_7351_1g5_98 ec83087_7351_1g5_31 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_7351_1g5_91)))))

private theorem ec83087_7351_1g5_464 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_16 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_148 ec83087_7351_1g5_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_382 p (ec83087_7351_1g5_358 p)

private theorem ec83087_7351_1g5_465 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_148 ec83087_7351_1g5_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_464 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7351_1g5_78 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_7351_1g5_9 p) (ec83087_7351_1g5_82 p))

private theorem ec83087_7351_1g5_466 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 9631721859317759999231)) ec83087_7351_1g5_211) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_211 Bool.false (nat_lit 9631721859317759999231) (ec83087_7351_1g5_463 p)

private theorem ec83087_7351_1g5_467 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_259 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_218 ec83087_7351_1g5_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_218 ec83087_7351_1g5_259 Bool.false Bool.false (ec83087_7351_1g5_462 p)

private theorem ec83087_7351_1g5_468 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 747519)) ec83087_7351_1g5_213) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_213 Bool.false (nat_lit 747519) (ec83087_7351_1g5_465 p)

private theorem ec83087_7351_1g5_469 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_258 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_214 ec83087_7351_1g5_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_214 ec83087_7351_1g5_258 Bool.false Bool.false (ec83087_7351_1g5_466 p)

private theorem ec83087_7351_1g5_470 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_89 p) (ec83087_7351_1g5_75 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_150 ec83087_7351_1g5_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_377 p (ec83087_7351_1g5_380 p)

private theorem ec83087_7351_1g5_471 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_150 ec83087_7351_1g5_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_470 p (ec83087_7351_1g5_77 p).2

private theorem ec83087_7351_1g5_472 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_109 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_100 p) (ec83087_7351_1g5_42 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_227 ec83087_7351_1g5_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_429 p (ec83087_7351_1g5_339 p)

private theorem ec83087_7351_1g5_473 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_227 ec83087_7351_1g5_166) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_472 p ((ec83087_7351_1g5_103 p).2.2.2.2.2.2.2.2.2.2.1 (ec83087_7351_1g5_273 p))

private theorem ec83087_7351_1g5_474 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 747519)) ec83087_7351_1g5_209) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_209 Bool.false (nat_lit 747519) (ec83087_7351_1g5_471 p)

private theorem ec83087_7351_1g5_475 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 255)) ec83087_7351_1g5_251) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_251 Bool.false (nat_lit 255) (ec83087_7351_1g5_473 p)

private theorem ec83087_7351_1g5_476 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7351_1g5_87 p) (ec83087_7351_1g5_76 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_146 ec83087_7351_1g5_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_391 p (ec83087_7351_1g5_394 p)

private theorem ec83087_7351_1g5_477 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_146 ec83087_7351_1g5_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_476 p (ec83087_7351_1g5_79 p).2

private theorem ec83087_7351_1g5_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 489894707199999)) ec83087_7351_1g5_207) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_207 Bool.false (nat_lit 489894707199999) (ec83087_7351_1g5_477 p)

private theorem ec83087_7351_1g5_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_208 ec83087_7351_1g5_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_208 ec83087_7351_1g5_212 Bool.false Bool.false (ec83087_7351_1g5_478 p)

private theorem ec83087_7351_1g5_480 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g5_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7351_1g5_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_144 ec83087_7351_1g5_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_408 p (ec83087_7351_1g5_406 p)

private theorem ec83087_7351_1g5_481 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_144 ec83087_7351_1g5_137) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_480 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_7351_1g5_482 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) (Nat.add ec83087_7351_1g5_151 ec83087_7351_1g5_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_376 p (ec83087_7351_1g5_437 p)

private theorem ec83087_7351_1g5_483 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 9631721859317759999231)) ec83087_7351_1g5_205) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_205 Bool.false (nat_lit 9631721859317759999231) (ec83087_7351_1g5_481 p)

private theorem ec83087_7351_1g5_484 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g5_34 ec83087_7351_1g5_14)) (Nat.add ec83087_7351_1g5_138 ec83087_7351_1g5_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_419 p (ec83087_7351_1g5_404 p)

private theorem ec83087_7351_1g5_485 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_206 ec83087_7351_1g5_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_206 ec83087_7351_1g5_204 Bool.false Bool.false (ec83087_7351_1g5_483 p)

private theorem ec83087_7351_1g5_486 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) (Nat.add ec83087_7351_1g5_147 ec83087_7351_1g5_119) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_390 p (ec83087_7351_1g5_437 p)

private theorem ec83087_7351_1g5_487 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7351_1g5_289 p) ec83087_7351_1g5_12 ec83087_7351_1g5_130 → @Eq Real ec83087_7351_1g5_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g5_34 ec83087_7351_1g5_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_199 ec83087_7351_1g5_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_301 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g5_34 ec83087_7351_1g5_14) ec83087_7351_1g5_12 ec83087_7351_1g5_199 ec83087_7351_1g5_130 (ec83087_7351_1g5_484 p)

private theorem ec83087_7351_1g5_488 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7351_1g5_70) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7351_1g5_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_127 ec83087_7351_1g5_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_432 p (ec83087_7351_1g5_402 p)

private theorem ec83087_7351_1g5_489 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_127 ec83087_7351_1g5_145) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_488 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_7351_1g5_490 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g5_15 ec83087_7351_1g5_70 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_125 ec83087_7351_1g5_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_427 p (ec83087_7351_1g5_410 p)

private theorem ec83087_7351_1g5_491 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_125 ec83087_7351_1g5_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_490 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_7351_1g5_492 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 376239135129599999969)) ec83087_7351_1g5_200) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_200 Bool.false (nat_lit 376239135129599999969) (ec83087_7351_1g5_489 p)

private theorem ec83087_7351_1g5_493 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 96317218593177599992319)) ec83087_7351_1g5_196) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_196 Bool.false (nat_lit 96317218593177599992319) (ec83087_7351_1g5_491 p)

private theorem ec83087_7351_1g5_494 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g5_101 ec83087_7351_1g5_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_134 ec83087_7351_1g5_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_420 p (ec83087_7351_1g5_423 p)

private theorem ec83087_7351_1g5_495 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_134 ec83087_7351_1g5_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_494 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_7351_1g5_98 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_7351_1g5_91)

private theorem ec83087_7351_1g5_496 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_253 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_197 ec83087_7351_1g5_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_197 ec83087_7351_1g5_253 Bool.false Bool.false (ec83087_7351_1g5_493 p)

private theorem ec83087_7351_1g5_497 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 9631721859317759999231)) ec83087_7351_1g5_192) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_192 Bool.false (nat_lit 9631721859317759999231) (ec83087_7351_1g5_495 p)

private theorem ec83087_7351_1g5_498 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_195 ec83087_7351_1g5_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_195 ec83087_7351_1g5_241 Bool.false Bool.false (ec83087_7351_1g5_497 p)

private theorem ec83087_7351_1g5_499 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7351_1g5_31) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7351_1g5_70) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_123 ec83087_7351_1g5_129) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_441 p (ec83087_7351_1g5_426 p)

private theorem ec83087_7351_1g5_500 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_123 ec83087_7351_1g5_129) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_499 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_7351_1g5_501 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_86 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_75 p) ec83087_7351_1g5_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_185 ec83087_7351_1g5_202) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_319 p (ec83087_7351_1g5_482 p)

private theorem ec83087_7351_1g5_502 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_185 ec83087_7351_1g5_202) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_501 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7351_1g5_75 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7351_1g5_22 p) ec83087_7351_1g5_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_7351_1g5_503 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_223 ec83087_7351_1g5_234) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_454 p (ec83087_7351_1g5_396 p)

private theorem ec83087_7351_1g5_504 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 3198032648601599999744)) ec83087_7351_1g5_193) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_193 Bool.true (nat_lit 3198032648601599999744) (ec83087_7351_1g5_500 p)

private theorem ec83087_7351_1g5_505 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 747519)) ec83087_7351_1g5_248) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_248 Bool.true (nat_lit 747519) (ec83087_7351_1g5_502 p)

private theorem ec83087_7351_1g5_506 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7351_1g5_83 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7351_1g5_76 p) ec83087_7351_1g5_43) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_182 ec83087_7351_1g5_198) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_325 p (ec83087_7351_1g5_486 p)

private theorem ec83087_7351_1g5_507 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_182 ec83087_7351_1g5_198) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_506 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7351_1g5_76 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7351_1g5_26 p) ec83087_7351_1g5_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_7351_1g5_508 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 489894707199999)) ec83087_7351_1g5_246) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_246 Bool.true (nat_lit 489894707199999) (ec83087_7351_1g5_507 p)

private theorem ec83087_7351_1g5_509 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_250 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_247 ec83087_7351_1g5_250) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_247 ec83087_7351_1g5_250 Bool.true Bool.true (ec83087_7351_1g5_508 p)

private theorem ec83087_7351_1g5_510 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_263 ec83087_7351_1g5_264) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_458 p (ec83087_7351_1g5_428 p)

private theorem ec83087_7351_1g5_511 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_226 ec83087_7351_1g5_215) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_442 p (ec83087_7351_1g5_468 p)

private theorem ec83087_7351_1g5_512 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_224 ec83087_7351_1g5_252) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_450 p (ec83087_7351_1g5_475 p)

private theorem ec83087_7351_1g5_513 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7351_1g5_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7351_1g5_34 ec83087_7351_1g5_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_199 ec83087_7351_1g5_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_487 p (ec83087_7351_1g5_413 p)

private theorem ec83087_7351_1g5_514 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_199 ec83087_7351_1g5_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_513 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec83087_7351_1g5_515 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.mul (Nat.succ (nat_lit 9631721859317759999231)) ec83087_7351_1g5_236) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_295 p ec83087_7351_1g5_236 Bool.false (nat_lit 9631721859317759999231) (ec83087_7351_1g5_514 p)

private theorem ec83087_7351_1g5_516 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_208 ec83087_7351_1g5_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_479 p (ec83087_7351_1g5_474 p)

private theorem ec83087_7351_1g5_517 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_126 ec83087_7351_1g5_194) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_445 p (ec83087_7351_1g5_504 p)

private theorem ec83087_7351_1g5_518 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_218 ec83087_7351_1g5_259) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_467 p (ec83087_7351_1g5_503 p)

private theorem ec83087_7351_1g5_519 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_279 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_274 ec83087_7351_1g5_279) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_274 ec83087_7351_1g5_279 Bool.false Bool.false (ec83087_7351_1g5_518 p)

private theorem ec83087_7351_1g5_520 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_206 ec83087_7351_1g5_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_485 p (ec83087_7351_1g5_492 p)

private theorem ec83087_7351_1g5_521 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_214 ec83087_7351_1g5_258) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_469 p (ec83087_7351_1g5_511 p)

private theorem ec83087_7351_1g5_522 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_283 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_270 ec83087_7351_1g5_283) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_270 ec83087_7351_1g5_283 Bool.false Bool.true (ec83087_7351_1g5_521 p)

private theorem ec83087_7351_1g5_523 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_247 ec83087_7351_1g5_250) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_509 p (ec83087_7351_1g5_505 p)

private theorem ec83087_7351_1g5_524 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_269 ec83087_7351_1g5_266) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_269 ec83087_7351_1g5_266 Bool.true Bool.false (ec83087_7351_1g5_523 p)

private theorem ec83087_7351_1g5_525 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_219 ec83087_7351_1g5_255) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_457 p (ec83087_7351_1g5_516 p)

private theorem ec83087_7351_1g5_526 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_195 ec83087_7351_1g5_241) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_498 p (ec83087_7351_1g5_515 p)

private theorem ec83087_7351_1g5_527 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_233 ec83087_7351_1g5_256) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_401 p (ec83087_7351_1g5_526 p)

private theorem ec83087_7351_1g5_528 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_197 ec83087_7351_1g5_253) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_496 p (ec83087_7351_1g5_520 p)

private theorem ec83087_7351_1g5_529 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_262 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_272 ec83087_7351_1g5_262) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_272 ec83087_7351_1g5_262 Bool.false Bool.false (ec83087_7351_1g5_527 p)

private theorem ec83087_7351_1g5_530 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_274 ec83087_7351_1g5_279) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_519 p (ec83087_7351_1g5_510 p)

private theorem ec83087_7351_1g5_531 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_269 ec83087_7351_1g5_266) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_524 p (ec83087_7351_1g5_512 p)

private theorem ec83087_7351_1g5_532 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_270 ec83087_7351_1g5_283) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_522 p (ec83087_7351_1g5_531 p)

private theorem ec83087_7351_1g5_533 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_272 ec83087_7351_1g5_262) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_529 p (ec83087_7351_1g5_528 p)

private theorem ec83087_7351_1g5_534 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) ec83087_7351_1g5_305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_284 ec83087_7351_1g5_305) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_303 p ec83087_7351_1g5_284 ec83087_7351_1g5_305 Bool.false Bool.true (ec83087_7351_1g5_533 p)

private theorem ec83087_7351_1g5_535 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7351_1g5_289 p) (Nat.add ec83087_7351_1g5_284 ec83087_7351_1g5_305) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7351_1g5_534 p (ec83087_7351_1g5_532 p)

private theorem ec83087_7351_1g5_536 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_7351_1g5_73 p) (ec83087_7351_1g5_107 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_7351_1g5_73 p) (ec83087_7351_1g5_107 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 3086643797786243249905316) ec83087_7351_1g5_111 (ec83087_7351_1g5_288 p) (Nat.add ec83087_7351_1g5_306 ec83087_7351_1g5_307) (ec83087_7351_1g5_303 p ec83087_7351_1g5_306 ec83087_7351_1g5_307 Bool.true Bool.true (ec83087_7351_1g5_303 p ec83087_7351_1g5_281 ec83087_7351_1g5_304 Bool.true Bool.false (ec83087_7351_1g5_303 p ec83087_7351_1g5_260 ec83087_7351_1g5_268 Bool.true Bool.false (ec83087_7351_1g5_303 p ec83087_7351_1g5_230 ec83087_7351_1g5_229 Bool.true Bool.true (ec83087_7351_1g5_295 p ec83087_7351_1g5_228 Bool.true (nat_lit 255) (ec83087_7351_1g5_407 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_7351_1g5_107 p) (ec83087_7351_1g5_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_7351_1g5_73 p) (ec83087_7351_1g5_107 p) h) (ec83087_7351_1g5_273 p)))) (ec83087_7351_1g5_517 p)) (ec83087_7351_1g5_525 p)) (ec83087_7351_1g5_530 p)) (ec83087_7351_1g5_535 p)) ((by decide +kernel))

private theorem ec83087_7667_1_7 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1

private theorem ec83087_7667_1_9 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)

private theorem ec83087_7667_1_32 :
    ∀ (y : Real) (s : Bool) (n d : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale ec83087_7667_1_23 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) s n d → OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) ec83087_7667_1_23 y) y s n d :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec83087_7667_1_23

private theorem ec83087_7667_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7667_1_15)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7667_1_15)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec83087_7667_1_15 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec83087_7667_1_15) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7667_1_9 p ec83087_7667_1_15 ((by decide +kernel))).2

private theorem ec83087_7667_1_57 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@Inv.inv Real Real.instInv (ec83087_7667_1_52 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec83087_7667_1_52 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7667_1_52 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7667_1_52 p))) (And (@LT.lt Real Real.instLT (ec83087_7667_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec83087_7667_1_52 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec83087_7667_1_52 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec83087_7667_1_52 p))) (@LE.le Real Real.instLE (ec83087_7667_1_52 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec83087_7667_1_52 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7667_1_52 p)

private theorem ec83087_7667_1_64 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7667_1_63 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7667_1_63 p))) (ec83087_7667_1_63 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7667_1_63 p)

private theorem ec83087_7667_1_66 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7667_1_62 p))) (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp (ec83087_7667_1_62 p))) (ec83087_7667_1_62 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (ec83087_7667_1_62 p)

private theorem ec83087_7667_1_69 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (Real.exp (ec83087_7667_1_63 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec83087_7667_1_64 p).1

private theorem ec83087_7667_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec83087_7667_1_51 ec83087_7667_1_14) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec83087_7667_1_14) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec83087_7667_1_14) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec83087_7667_1_51 ec83087_7667_1_14 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

private theorem ec83087_7667_1_118 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108

private theorem ec83087_7667_1_119 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 ec83087_7667_1_21 ec83087_7667_1_108 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108

private theorem ec83087_7667_1_122 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_21 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108

private theorem ec83087_7667_1_164 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec83087_7667_1_84 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec83087_7667_1_61 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7667_1_84 p) (ec83087_7667_1_61 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_7667_1_32 (ec83087_7667_1_61 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

private theorem ec83087_7667_1_195 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 ec83087_7667_1_4 ec83087_7667_1_38 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 ec83087_7667_1_4 ec83087_7667_1_87 ec83087_7667_1_38 ec83087_7667_1_119

private theorem ec83087_7667_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_95 (ec83087_7667_1_242 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)

private theorem ec83087_7667_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82583577637688443344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82583577637688443344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82583577637688443344) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)

private theorem ec83087_7667_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82583577637688443344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82583577637688443344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82583577637688443344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)

private theorem ec83087_7667_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82583577637688443344) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82583577637688443344) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82583577637688443344) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)

private theorem ec83087_7667_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec83087_7667_1_246 p)

private theorem ec83087_7667_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_13 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_94) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_94 (ec83087_7667_1_13 p) (ec83087_7667_1_240 p) (ec83087_7667_1_243 p)

private theorem ec83087_7667_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_94 (ec83087_7667_1_240 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_94 (ec83087_7667_1_13 p) (ec83087_7667_1_240 p) (ec83087_7667_1_243 p)

private theorem ec83087_7667_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_93 (ec83087_7667_1_238 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_93 (ec83087_7667_1_63 p) (ec83087_7667_1_238 p) (ec83087_7667_1_261 p)

private theorem ec83087_7667_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_92 (ec83087_7667_1_237 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_92 (ec83087_7667_1_76 p) (ec83087_7667_1_237 p) (ec83087_7667_1_262 p)

private theorem ec83087_7667_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_90 (ec83087_7667_1_236 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_90 (ec83087_7667_1_62 p) (ec83087_7667_1_236 p) (ec83087_7667_1_263 p)

private theorem ec83087_7667_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_85 (ec83087_7667_1_235 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_85 (ec83087_7667_1_75 p) (ec83087_7667_1_235 p) (ec83087_7667_1_264 p)

private theorem ec83087_7667_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7667_1_76 p) (ec83087_7667_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_157 ec83087_7667_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_253 p (ec83087_7667_1_76 p) (ec83087_7667_1_13 p) ec83087_7667_1_157 ec83087_7667_1_161 (ec83087_7667_1_245 p ec83087_7667_1_92 (ec83087_7667_1_76 p) (ec83087_7667_1_237 p) (ec83087_7667_1_262 p)) (ec83087_7667_1_260 p)

private theorem ec83087_7667_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_157 ec83087_7667_1_161) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_266 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7667_1_65 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_7667_1_7 p) (ec83087_7667_1_69 p))

private theorem ec83087_7667_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_30 p) ec83087_7667_1_136 → @LE.le Real Real.instLE (ec83087_7667_1_75 p) (ec83087_7667_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_151 ec83087_7667_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_253 p (ec83087_7667_1_75 p) (ec83087_7667_1_30 p) ec83087_7667_1_151 ec83087_7667_1_136 (ec83087_7667_1_245 p ec83087_7667_1_85 (ec83087_7667_1_75 p) (ec83087_7667_1_235 p) (ec83087_7667_1_264 p))

private theorem ec83087_7667_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_81 (ec83087_7667_1_232 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_81 (ec83087_7667_1_59 p) (ec83087_7667_1_232 p) (ec83087_7667_1_265 p)

private theorem ec83087_7667_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_81 (ec83087_7667_1_59 p) (ec83087_7667_1_232 p) (ec83087_7667_1_265 p)

private theorem ec83087_7667_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_59 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_81) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_81 (ec83087_7667_1_59 p) (ec83087_7667_1_232 p) (ec83087_7667_1_265 p)

private theorem ec83087_7667_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 19)) ec83087_7667_1_199) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_199 Bool.false (nat_lit 19) (ec83087_7667_1_267 p)

private theorem ec83087_7667_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_76 p) (ec83087_7667_1_63 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_159 ec83087_7667_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (ec83087_7667_1_63 p) (ec83087_7667_1_76 p) ec83087_7667_1_159 ec83087_7667_1_156 (ec83087_7667_1_245 p ec83087_7667_1_93 (ec83087_7667_1_63 p) (ec83087_7667_1_238 p) (ec83087_7667_1_261 p)) (ec83087_7667_1_247 p ec83087_7667_1_92 (ec83087_7667_1_76 p) (ec83087_7667_1_237 p) (ec83087_7667_1_262 p))

private theorem ec83087_7667_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_159 ec83087_7667_1_156) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_273 p (ec83087_7667_1_64 p).2

private theorem ec83087_7667_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_80 (ec83087_7667_1_231 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_80 (ec83087_7667_1_72 p) (ec83087_7667_1_231 p) (ec83087_7667_1_269 p)

private theorem ec83087_7667_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_72 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_80 (ec83087_7667_1_72 p) (ec83087_7667_1_231 p) (ec83087_7667_1_269 p)

private theorem ec83087_7667_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_80) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_80 (ec83087_7667_1_72 p) (ec83087_7667_1_231 p) (ec83087_7667_1_269 p)

private theorem ec83087_7667_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_224 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_202 ec83087_7667_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_202 ec83087_7667_1_224 Bool.false Bool.true (ec83087_7667_1_272 p)

private theorem ec83087_7667_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 19)) ec83087_7667_1_198) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_198 Bool.false (nat_lit 19) (ec83087_7667_1_274 p)

private theorem ec83087_7667_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_59 p)) ec83087_7667_1_149 → @Eq Real (ec83087_7667_1_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_59 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_147 ec83087_7667_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_252 p (ec83087_7667_1_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_59 p)) ec83087_7667_1_147 ec83087_7667_1_149 (ec83087_7667_1_276 p)

private theorem ec83087_7667_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_56 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_78 (ec83087_7667_1_56 p) (ec83087_7667_1_230 p) (ec83087_7667_1_275 p)

private theorem ec83087_7667_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_78) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_78 (ec83087_7667_1_56 p) (ec83087_7667_1_230 p) (ec83087_7667_1_275 p)

private theorem ec83087_7667_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_78 (ec83087_7667_1_230 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_78 (ec83087_7667_1_56 p) (ec83087_7667_1_230 p) (ec83087_7667_1_275 p)

private theorem ec83087_7667_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_56 p))) ec83087_7667_1_146 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec83087_7667_1_246 p) (ec83087_7667_1_56 p) ec83087_7667_1_146 (ec83087_7667_1_282 p)

private theorem ec83087_7667_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_7667_1_13 p)) ec83087_7667_1_163 → @Eq Real (ec83087_7667_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_7667_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_145 ec83087_7667_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_252 p (ec83087_7667_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_7667_1_13 p)) ec83087_7667_1_145 ec83087_7667_1_163 (ec83087_7667_1_281 p)

private theorem ec83087_7667_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_77 (ec83087_7667_1_70 p) (ec83087_7667_1_225 p) (ec83087_7667_1_283 p)

private theorem ec83087_7667_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_70 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_77) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_77 (ec83087_7667_1_70 p) (ec83087_7667_1_225 p) (ec83087_7667_1_283 p)

private theorem ec83087_7667_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_77 (ec83087_7667_1_225 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_77 (ec83087_7667_1_70 p) (ec83087_7667_1_225 p) (ec83087_7667_1_283 p)

private theorem ec83087_7667_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_59 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_7667_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_162 ec83087_7667_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) (ec83087_7667_1_13 p)) (ec83087_7667_1_59 p) ec83087_7667_1_162 ec83087_7667_1_150 (ec83087_7667_1_251 p (ec83087_7667_1_13 p) ec83087_7667_1_160 (nat_lit 70) (ec83087_7667_1_245 p ec83087_7667_1_94 (ec83087_7667_1_13 p) (ec83087_7667_1_240 p) (ec83087_7667_1_243 p))) (ec83087_7667_1_270 p)

private theorem ec83087_7667_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_162 ec83087_7667_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_289 p (ec83087_7667_1_9 p ec83087_7667_1_17 ((by decide +kernel))).2.2.1

private theorem ec83087_7667_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_70 p) ec83087_7667_1_144 → @Eq Real (ec83087_7667_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_56 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_146 ec83087_7667_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_56 p)) (ec83087_7667_1_70 p) ec83087_7667_1_146 ec83087_7667_1_144 (ec83087_7667_1_284 p)

private theorem ec83087_7667_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_88 p) ec83087_7667_1_109 → @Eq Real (ec83087_7667_1_88 p) (ec83087_7667_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_141 ec83087_7667_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (ec83087_7667_1_70 p) (ec83087_7667_1_88 p) ec83087_7667_1_141 ec83087_7667_1_109 (ec83087_7667_1_287 p)

private theorem ec83087_7667_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_74 ec83087_7667_1_10 (ec83087_7667_1_221 p) (ec83087_7667_1_288 p)

private theorem ec83087_7667_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_74 (ec83087_7667_1_221 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_74 ec83087_7667_1_10 (ec83087_7667_1_221 p) (ec83087_7667_1_288 p)

private theorem ec83087_7667_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_74) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_74 ec83087_7667_1_10 (ec83087_7667_1_221 p) (ec83087_7667_1_288 p)

private theorem ec83087_7667_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_170 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_197 ec83087_7667_1_170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_197 ec83087_7667_1_170 Bool.false Bool.false (ec83087_7667_1_290 p)

private theorem ec83087_7667_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_10)) (Nat.mul (nat_lit 10) ec83087_7667_1_138) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p ec83087_7667_1_10 ec83087_7667_1_138 (nat_lit 10) (ec83087_7667_1_295 p)

private theorem ec83087_7667_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7667_1_10) (Nat.mul (nat_lit 256) ec83087_7667_1_139) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_254 p ec83087_7667_1_10 ec83087_7667_1_139 (nat_lit 256) (ec83087_7667_1_293 p)

private theorem ec83087_7667_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_30 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_67 (ec83087_7667_1_30 p) (ec83087_7667_1_220 p) (ec83087_7667_1_294 p)

private theorem ec83087_7667_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_30 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_67) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_67 (ec83087_7667_1_30 p) (ec83087_7667_1_220 p) (ec83087_7667_1_294 p)

private theorem ec83087_7667_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_67 (ec83087_7667_1_220 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_67 (ec83087_7667_1_30 p) (ec83087_7667_1_220 p) (ec83087_7667_1_294 p)

private theorem ec83087_7667_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_75 p) (ec83087_7667_1_62 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_155 ec83087_7667_1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (ec83087_7667_1_62 p) (ec83087_7667_1_75 p) ec83087_7667_1_155 ec83087_7667_1_152 (ec83087_7667_1_245 p ec83087_7667_1_90 (ec83087_7667_1_62 p) (ec83087_7667_1_236 p) (ec83087_7667_1_263 p)) (ec83087_7667_1_247 p ec83087_7667_1_85 (ec83087_7667_1_75 p) (ec83087_7667_1_235 p) (ec83087_7667_1_264 p))

private theorem ec83087_7667_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_155 ec83087_7667_1_152) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_302 p (ec83087_7667_1_66 p).2

private theorem ec83087_7667_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) ec83087_7667_1_11 ec83087_7667_1_133 → @Eq Real ec83087_7667_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_142 ec83087_7667_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_10) ec83087_7667_1_11 ec83087_7667_1_142 ec83087_7667_1_133 (ec83087_7667_1_297 p)

private theorem ec83087_7667_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_56 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec83087_7667_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_145 ec83087_7667_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_285 p (ec83087_7667_1_254 p (ec83087_7667_1_13 p) ec83087_7667_1_161 (nat_lit 50) (ec83087_7667_1_260 p))

private theorem ec83087_7667_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_145 ec83087_7667_1_163) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_305 p (ec83087_7667_1_43 p).2.1

private theorem ec83087_7667_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7667_1_30 p))) (Nat.mul (nat_lit 10000) ec83087_7667_1_137) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p (ec83087_7667_1_30 p) ec83087_7667_1_137 (nat_lit 10000) (ec83087_7667_1_300 p)

private theorem ec83087_7667_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_55 (ec83087_7667_1_218 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_55 ec83087_7667_1_11 (ec83087_7667_1_218 p) (ec83087_7667_1_301 p)

private theorem ec83087_7667_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_55 ec83087_7667_1_11 (ec83087_7667_1_218 p) (ec83087_7667_1_301 p)

private theorem ec83087_7667_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_55) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_55 ec83087_7667_1_11 (ec83087_7667_1_218 p) (ec83087_7667_1_301 p)

private theorem ec83087_7667_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 13107199999)) ec83087_7667_1_193) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_193 Bool.false (nat_lit 13107199999) (ec83087_7667_1_303 p)

private theorem ec83087_7667_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_71 p) ec83087_7667_1_132 → @Eq Real (ec83087_7667_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7667_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_140 ec83087_7667_1_132) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7667_1_30 p)) (ec83087_7667_1_71 p) ec83087_7667_1_140 ec83087_7667_1_132 (ec83087_7667_1_307 p)

private theorem ec83087_7667_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_216 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_194 ec83087_7667_1_216) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_194 ec83087_7667_1_216 Bool.false Bool.false (ec83087_7667_1_306 p)

private theorem ec83087_7667_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_54 (ec83087_7667_1_215 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_54 (ec83087_7667_1_71 p) (ec83087_7667_1_215 p) (ec83087_7667_1_308 p)

private theorem ec83087_7667_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_54 (ec83087_7667_1_71 p) (ec83087_7667_1_215 p) (ec83087_7667_1_308 p)

private theorem ec83087_7667_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_54 (ec83087_7667_1_71 p) (ec83087_7667_1_215 p) (ec83087_7667_1_308 p)

private theorem ec83087_7667_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_196 ec83087_7667_1_200) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_196 ec83087_7667_1_200 Bool.false Bool.false (ec83087_7667_1_311 p)

private theorem ec83087_7667_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_71 p))) (Nat.mul (nat_lit 65536) ec83087_7667_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p (ec83087_7667_1_71 p) ec83087_7667_1_131 (nat_lit 65536) (ec83087_7667_1_315 p)

private theorem ec83087_7667_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_49 ec83087_7667_1_8 (ec83087_7667_1_211 p) (ec83087_7667_1_314 p)

private theorem ec83087_7667_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_49 (ec83087_7667_1_211 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_49 ec83087_7667_1_8 (ec83087_7667_1_211 p) (ec83087_7667_1_314 p)

private theorem ec83087_7667_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_49 ec83087_7667_1_8 (ec83087_7667_1_211 p) (ec83087_7667_1_314 p)

private theorem ec83087_7667_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_8)) (Nat.mul (nat_lit 10) ec83087_7667_1_128) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p ec83087_7667_1_8 ec83087_7667_1_128 (nat_lit 10) (ec83087_7667_1_319 p)

private theorem ec83087_7667_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_63 p) ec83087_7667_1_33) ec83087_7667_1_183 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_63 p) ec83087_7667_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_135 ec83087_7667_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_250 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_63 p) ec83087_7667_1_33) ec83087_7667_1_135 ec83087_7667_1_183 (ec83087_7667_1_318 p)

private theorem ec83087_7667_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_28 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_48 (ec83087_7667_1_28 p) (ec83087_7667_1_210 p) (ec83087_7667_1_320 p)

private theorem ec83087_7667_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_48 (ec83087_7667_1_210 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_48 (ec83087_7667_1_28 p) (ec83087_7667_1_210 p) (ec83087_7667_1_320 p)

private theorem ec83087_7667_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_28 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_48) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_48 (ec83087_7667_1_28 p) (ec83087_7667_1_210 p) (ec83087_7667_1_320 p)

private theorem ec83087_7667_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_11) ec83087_7667_1_134 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7667_1_26 ec83087_7667_1_11)) (Nat.add ec83087_7667_1_130 ec83087_7667_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec83087_7667_1_246 p) ec83087_7667_1_26 ec83087_7667_1_11 ec83087_7667_1_130 ec83087_7667_1_134 (ec83087_7667_1_322 p)

private theorem ec83087_7667_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7667_1_28 p))) (Nat.mul (nat_lit 300) ec83087_7667_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p (ec83087_7667_1_28 p) ec83087_7667_1_125 (nat_lit 300) (ec83087_7667_1_324 p)

private theorem ec83087_7667_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_44 ec83087_7667_1_12 (ec83087_7667_1_209 p) (ec83087_7667_1_325 p)

private theorem ec83087_7667_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_44) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_44 ec83087_7667_1_12 (ec83087_7667_1_209 p) (ec83087_7667_1_325 p)

private theorem ec83087_7667_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_44 (ec83087_7667_1_209 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_44 ec83087_7667_1_12 (ec83087_7667_1_209 p) (ec83087_7667_1_325 p)

private theorem ec83087_7667_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_72 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_59 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_147 ec83087_7667_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_280 p (ec83087_7667_1_271 p)

private theorem ec83087_7667_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_147 ec83087_7667_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_332 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (ec83087_7667_1_53 p)).1

private theorem ec83087_7667_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_73 p) ec83087_7667_1_116 → @Eq Real (ec83087_7667_1_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7667_1_28 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_129 ec83087_7667_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7667_1_28 p)) (ec83087_7667_1_73 p) ec83087_7667_1_129 ec83087_7667_1_116 (ec83087_7667_1_328 p)

private theorem ec83087_7667_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) ec83087_7667_1_91 ec83087_7667_1_104 → @Eq Real ec83087_7667_1_91 ec83087_7667_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_123 ec83087_7667_1_104) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p ec83087_7667_1_12 ec83087_7667_1_91 ec83087_7667_1_123 ec83087_7667_1_104 (ec83087_7667_1_329 p)

private theorem ec83087_7667_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_39 (ec83087_7667_1_73 p) (ec83087_7667_1_201 p) (ec83087_7667_1_331 p)

private theorem ec83087_7667_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_39 (ec83087_7667_1_201 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_39 (ec83087_7667_1_73 p) (ec83087_7667_1_201 p) (ec83087_7667_1_331 p)

private theorem ec83087_7667_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_39 (ec83087_7667_1_73 p) (ec83087_7667_1_201 p) (ec83087_7667_1_331 p)

private theorem ec83087_7667_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_73 p))) (Nat.mul (nat_lit 65536) ec83087_7667_1_117) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p (ec83087_7667_1_73 p) ec83087_7667_1_117 (nat_lit 65536) (ec83087_7667_1_336 p)

private theorem ec83087_7667_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_89 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_34 (ec83087_7667_1_89 p) (ec83087_7667_1_178 p) (ec83087_7667_1_337 p)

private theorem ec83087_7667_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_34 (ec83087_7667_1_178 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_34 (ec83087_7667_1_89 p) (ec83087_7667_1_178 p) (ec83087_7667_1_337 p)

private theorem ec83087_7667_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_89 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_34) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_34 (ec83087_7667_1_89 p) (ec83087_7667_1_178 p) (ec83087_7667_1_337 p)

private theorem ec83087_7667_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_31 ec83087_7667_1_153 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_31 (ec83087_7667_1_88 p) ec83087_7667_1_153 (ec83087_7667_1_341 p)

private theorem ec83087_7667_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_88 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_31 (ec83087_7667_1_88 p) ec83087_7667_1_153 (ec83087_7667_1_341 p)

private theorem ec83087_7667_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (ec83087_7667_1_88 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_31) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_31 (ec83087_7667_1_88 p) ec83087_7667_1_153 (ec83087_7667_1_341 p)

private theorem ec83087_7667_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_62 p) ec83087_7667_1_33) ec83087_7667_1_180 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_62 p) ec83087_7667_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_124 ec83087_7667_1_180) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_250 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_62 p) ec83087_7667_1_33) ec83087_7667_1_124 ec83087_7667_1_180 (ec83087_7667_1_339 p)

private theorem ec83087_7667_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_72 p) ec83087_7667_1_148 → @Eq Real (ec83087_7667_1_89 p) (ec83087_7667_1_72 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_114 ec83087_7667_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_252 p (ec83087_7667_1_89 p) (ec83087_7667_1_72 p) ec83087_7667_1_114 ec83087_7667_1_148 (ec83087_7667_1_342 p)

private theorem ec83087_7667_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_20 ec83087_7667_1_113 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_20 ec83087_7667_1_58 ec83087_7667_1_113 (ec83087_7667_1_343 p)

private theorem ec83087_7667_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_20 ec83087_7667_1_58 ec83087_7667_1_113 (ec83087_7667_1_343 p)

private theorem ec83087_7667_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_20) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_20 ec83087_7667_1_58 ec83087_7667_1_113 (ec83087_7667_1_343 p)

private theorem ec83087_7667_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_89 p) ec83087_7667_1_115 → @LT.lt Real Real.instLT (ec83087_7667_1_88 p) (ec83087_7667_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_110 ec83087_7667_1_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_250 p (ec83087_7667_1_88 p) (ec83087_7667_1_89 p) ec83087_7667_1_110 ec83087_7667_1_115 (ec83087_7667_1_344 p)

private theorem ec83087_7667_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (ec83087_7667_1_75 p) (ec83087_7667_1_30 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_151 ec83087_7667_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_268 p (ec83087_7667_1_299 p)

private theorem ec83087_7667_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_151 ec83087_7667_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_352 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false (ec83087_7667_1_68 p) (ec83087_7667_1_18 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.1 (ec83087_7667_1_66 p).1)

private theorem ec83087_7667_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 ec83087_7667_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p ec83087_7667_1_5 ec83087_7667_1_91 ec83087_7667_1_40 (ec83087_7667_1_348 p)

private theorem ec83087_7667_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_91 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 ec83087_7667_1_5) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p ec83087_7667_1_5 ec83087_7667_1_91 ec83087_7667_1_40 (ec83087_7667_1_348 p)

private theorem ec83087_7667_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) ec83087_7667_1_5 ec83087_7667_1_40 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_244 p ec83087_7667_1_5 ec83087_7667_1_91 ec83087_7667_1_40 (ec83087_7667_1_348 p)

private theorem ec83087_7667_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7667_1_58)) (Nat.mul (nat_lit 594) ec83087_7667_1_105) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p ec83087_7667_1_58 ec83087_7667_1_105 (nat_lit 594) (ec83087_7667_1_349 p)

private theorem ec83087_7667_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7667_1_58) (Nat.mul (nat_lit 100) ec83087_7667_1_106) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_254 p ec83087_7667_1_58 ec83087_7667_1_106 (nat_lit 100) (ec83087_7667_1_350 p)

private theorem ec83087_7667_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) ec83087_7667_1_8 ec83087_7667_1_127 → @Eq Real ec83087_7667_1_8 ec83087_7667_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_105 ec83087_7667_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p ec83087_7667_1_58 ec83087_7667_1_8 ec83087_7667_1_105 ec83087_7667_1_127 (ec83087_7667_1_349 p)

private theorem ec83087_7667_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 13107199999)) ec83087_7667_1_189) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_189 Bool.false (nat_lit 13107199999) (ec83087_7667_1_353 p)

private theorem ec83087_7667_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec83087_7667_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec83087_7667_1_95 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_245 p (nat_lit 1) ec83087_7667_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82583577637688443344)) (ec83087_7667_1_356 p)

private theorem ec83087_7667_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p)) ec83087_7667_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec83087_7667_1_95 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_247 p (nat_lit 1) ec83087_7667_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82583577637688443344)) (ec83087_7667_1_356 p)

private theorem ec83087_7667_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (ec83087_7667_1_28 p) ec83087_7667_1_126 → @LE.le Real Real.instLE ec83087_7667_1_91 (ec83087_7667_1_28 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_103 ec83087_7667_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_253 p ec83087_7667_1_91 (ec83087_7667_1_28 p) ec83087_7667_1_103 ec83087_7667_1_126 (ec83087_7667_1_354 p)

private theorem ec83087_7667_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7667_1_10) ec83087_7667_1_143 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7667_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7667_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_111 ec83087_7667_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_253 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7667_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7667_1_10) ec83087_7667_1_111 ec83087_7667_1_143 (ec83087_7667_1_357 p)

private theorem ec83087_7667_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec83087_7667_1_23) (Nat.mul (nat_lit 1048576) ec83087_7667_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_254 p ec83087_7667_1_23 ec83087_7667_1_99 (nat_lit 1048576) (ec83087_7667_1_362 p)

private theorem ec83087_7667_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7667_1_23)) (Nat.mul (nat_lit 69) ec83087_7667_1_98) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_251 p ec83087_7667_1_23 ec83087_7667_1_98 (nat_lit 69) (ec83087_7667_1_361 p)

private theorem ec83087_7667_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec83087_7667_1_56 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_146 ec83087_7667_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_291 p (ec83087_7667_1_286 p)

private theorem ec83087_7667_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_146 ec83087_7667_1_144) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_367 p (ec83087_7667_1_57 p).1

private theorem ec83087_7667_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7667_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add (nat_lit 0) ec83087_7667_1_99) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_250 p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7667_1_23 (nat_lit 0) ec83087_7667_1_99 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec83087_7667_1_246 p)) (ec83087_7667_1_362 p)

private theorem ec83087_7667_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add (nat_lit 0) ec83087_7667_1_99) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_369 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

private theorem ec83087_7667_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7667_1_58) ec83087_7667_1_112 → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7667_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7667_1_58) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_102 ec83087_7667_1_112) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_250 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7667_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7667_1_58) ec83087_7667_1_102 ec83087_7667_1_112 (ec83087_7667_1_366 p)

private theorem ec83087_7667_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_191 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_188 ec83087_7667_1_191) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_188 ec83087_7667_1_191 Bool.false Bool.false (ec83087_7667_1_368 p)

private theorem ec83087_7667_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 5890158415031828479)) ec83087_7667_1_101) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_101 Bool.true (nat_lit 5890158415031828479) (ec83087_7667_1_370 p)

private theorem ec83087_7667_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_196 ec83087_7667_1_200) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_317 p (ec83087_7667_1_279 p)

private theorem ec83087_7667_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_63 p) ec83087_7667_1_33) (Nat.add ec83087_7667_1_158 ec83087_7667_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_249 p (ec83087_7667_1_63 p) ec83087_7667_1_33 ec83087_7667_1_158 ec83087_7667_1_100 (ec83087_7667_1_247 p ec83087_7667_1_93 (ec83087_7667_1_63 p) (ec83087_7667_1_238 p) (ec83087_7667_1_261 p)) (ec83087_7667_1_365 p)

private theorem ec83087_7667_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7667_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec83087_7667_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_142 ec83087_7667_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_304 p (ec83087_7667_1_310 p)

private theorem ec83087_7667_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_142 ec83087_7667_1_133) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_376 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec83087_7667_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_7667_1_186) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_186 Bool.false (nat_lit 257698037759999999) (ec83087_7667_1_377 p)

private theorem ec83087_7667_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_89 p) (ec83087_7667_1_72 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_114 ec83087_7667_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_347 p (ec83087_7667_1_277 p)

private theorem ec83087_7667_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_114 ec83087_7667_1_148) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_379 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7667_1_86 p) (ec83087_7667_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec83087_7667_1_86 p) (ec83087_7667_1_60 p) Bool.false (nat_lit 1) (nat_lit 0) (ec83087_7667_1_32 (ec83087_7667_1_60 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)))

private theorem ec83087_7667_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_62 p) ec83087_7667_1_33) (Nat.add ec83087_7667_1_154 ec83087_7667_1_100) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_249 p (ec83087_7667_1_62 p) ec83087_7667_1_33 ec83087_7667_1_154 ec83087_7667_1_100 (ec83087_7667_1_247 p ec83087_7667_1_90 (ec83087_7667_1_62 p) (ec83087_7667_1_236 p) (ec83087_7667_1_263 p)) (ec83087_7667_1_365 p)

private theorem ec83087_7667_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_71 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) (ec83087_7667_1_30 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_140 ec83087_7667_1_132) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_312 p (ec83087_7667_1_316 p)

private theorem ec83087_7667_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_140 ec83087_7667_1_132) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_382 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7667_1_18 p) ec83087_7667_1_19 ((by decide +kernel))).2.2.1

private theorem ec83087_7667_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_175 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_181 ec83087_7667_1_175) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_181 ec83087_7667_1_175 Bool.false Bool.false (ec83087_7667_1_380 p)

private theorem ec83087_7667_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 1310719)) ec83087_7667_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_184 Bool.false (nat_lit 1310719) (ec83087_7667_1_383 p)

private theorem ec83087_7667_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7667_1_26 ec83087_7667_1_11)) (Nat.add ec83087_7667_1_130 ec83087_7667_1_134) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_327 p (ec83087_7667_1_309 p)

private theorem ec83087_7667_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_185 ec83087_7667_1_217) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_185 ec83087_7667_1_217 Bool.false Bool.false (ec83087_7667_1_385 p)

private theorem ec83087_7667_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_88 p) (ec83087_7667_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_141 ec83087_7667_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_292 p (ec83087_7667_1_345 p)

private theorem ec83087_7667_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_141 ec83087_7667_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_388 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.false (ec83087_7667_1_84 p) (ec83087_7667_1_61 p) (ec83087_7667_1_164 p))

private theorem ec83087_7667_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec83087_7667_1_246 p) ec83087_7667_1_12 ec83087_7667_1_121 → @Eq Real ec83087_7667_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7667_1_26 ec83087_7667_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_182 ec83087_7667_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_255 p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7667_1_26 ec83087_7667_1_11) ec83087_7667_1_12 ec83087_7667_1_182 ec83087_7667_1_121 (ec83087_7667_1_386 p)

private theorem ec83087_7667_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_212 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_176 ec83087_7667_1_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_176 ec83087_7667_1_212 Bool.false Bool.false (ec83087_7667_1_389 p)

private theorem ec83087_7667_1_392 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec83087_7667_1_58) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec83087_7667_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_111 ec83087_7667_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_364 p (ec83087_7667_1_298 p)

private theorem ec83087_7667_1_393 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_111 ec83087_7667_1_143) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_392 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec83087_7667_1_394 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 10066329599999999)) ec83087_7667_1_177) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_177 Bool.false (nat_lit 10066329599999999) (ec83087_7667_1_393 p)

private theorem ec83087_7667_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (ec83087_7667_1_73 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 300) (ec83087_7667_1_28 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_129 ec83087_7667_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_334 p (ec83087_7667_1_338 p)

private theorem ec83087_7667_1_396 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_129 ec83087_7667_1_116) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_395 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (ec83087_7667_1_16 p) ec83087_7667_1_22 ((by decide +kernel))).2.2.1

private theorem ec83087_7667_1_397 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_214 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_179 ec83087_7667_1_214) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_179 ec83087_7667_1_214 Bool.false Bool.false (ec83087_7667_1_394 p)

private theorem ec83087_7667_1_398 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7667_1_8 ec83087_7667_1_58 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_105 ec83087_7667_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_359 p (ec83087_7667_1_321 p)

private theorem ec83087_7667_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_105 ec83087_7667_1_127) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_398 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.false)

private theorem ec83087_7667_1_400 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 858993459199999)) ec83087_7667_1_174) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_174 Bool.false (nat_lit 858993459199999) (ec83087_7667_1_396 p)

private theorem ec83087_7667_1_401 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 2576980377599999999)) ec83087_7667_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_172 Bool.false (nat_lit 2576980377599999999) (ec83087_7667_1_399 p)

private theorem ec83087_7667_1_402 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real Real.instLE ec83087_7667_1_91 (ec83087_7667_1_28 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_103 ec83087_7667_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_363 p (ec83087_7667_1_326 p)

private theorem ec83087_7667_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_187 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_173 ec83087_7667_1_187) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_173 ec83087_7667_1_187 Bool.false Bool.false (ec83087_7667_1_401 p)

private theorem ec83087_7667_1_404 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7667_1_91 ec83087_7667_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_123 ec83087_7667_1_104) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_335 p (ec83087_7667_1_355 p)

private theorem ec83087_7667_1_405 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_123 ec83087_7667_1_104) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_404 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.false ec83087_7667_1_87 Bool.false (nat_lit 10000000000) (nat_lit 1) ec83087_7667_1_79)

private theorem ec83087_7667_1_406 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (ec83087_7667_1_88 p) (ec83087_7667_1_89 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_110 ec83087_7667_1_115) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_351 p (ec83087_7667_1_340 p)

private theorem ec83087_7667_1_407 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_103 ec83087_7667_1_126) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_402 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.false ec83087_7667_1_87 (ec83087_7667_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec83087_7667_1_21 ec83087_7667_1_108 (Nat.add ec83087_7667_1_42 ec83087_7667_1_50) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7667_1_87 (nat_lit 0) (ec83087_7667_1_24 ec83087_7667_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec83087_7667_1_120) (ec83087_7667_1_122 ec83087_7667_1_4 ec83087_7667_1_87 ec83087_7667_1_38 ec83087_7667_1_119) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec83087_7667_1_120 ec83087_7667_1_42 ec83087_7667_1_50 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec83087_7667_1_120 ec83087_7667_1_35 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec83087_7667_1_120 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec83087_7667_1_23 (nat_lit 0) ec83087_7667_1_29 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec83087_7667_1_120) (ec83087_7667_1_118 (nat_lit 1) ec83087_7667_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7667_1_195) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec83087_7667_1_120 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec83087_7667_1_23) ec83087_7667_1_87 ec83087_7667_1_36 ec83087_7667_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec83087_7667_1_120 ec83087_7667_1_23 ec83087_7667_1_27 (nat_lit 10000000000) (ec83087_7667_1_122 (nat_lit 1) ec83087_7667_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec83087_7667_1_195)) (ec83087_7667_1_118 ec83087_7667_1_4 ec83087_7667_1_87 ec83087_7667_1_38 ec83087_7667_1_119) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec83087_7667_1_87 ec83087_7667_1_23 Bool.false (nat_lit 10000000000) (nat_lit 0) ec83087_7667_1_79)))))

private theorem ec83087_7667_1_408 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_7667_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_168 Bool.false (nat_lit 257698037759999999) (ec83087_7667_1_405 p)

private theorem ec83087_7667_1_409 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_7667_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_169 Bool.false (nat_lit 257698037759999999) (ec83087_7667_1_407 p)

private theorem ec83087_7667_1_410 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_171 ec83087_7667_1_190) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_171 ec83087_7667_1_190 Bool.false Bool.false (ec83087_7667_1_409 p)

private theorem ec83087_7667_1_411 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_188 ec83087_7667_1_191) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_372 p (ec83087_7667_1_333 p)

private theorem ec83087_7667_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_71 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_63 p) ec83087_7667_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_135 ec83087_7667_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_323 p (ec83087_7667_1_375 p)

private theorem ec83087_7667_1_413 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_135 ec83087_7667_1_183) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_412 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7667_1_63 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7667_1_18 p) ec83087_7667_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 5000))).1)

private theorem ec83087_7667_1_414 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 19)) ec83087_7667_1_207) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_207 Bool.true (nat_lit 19) (ec83087_7667_1_413 p)

private theorem ec83087_7667_1_415 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec83087_7667_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec83087_7667_1_58) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_102 ec83087_7667_1_112) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_371 p (ec83087_7667_1_358 p)

private theorem ec83087_7667_1_416 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_102 ec83087_7667_1_112) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_415 p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false_q842.1

private theorem ec83087_7667_1_417 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 85563801599999999)) ec83087_7667_1_165) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_165 Bool.true (nat_lit 85563801599999999) (ec83087_7667_1_416 p)

private theorem ec83087_7667_1_418 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_166 ec83087_7667_1_219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_166 ec83087_7667_1_219 Bool.true Bool.false (ec83087_7667_1_417 p)

private theorem ec83087_7667_1_419 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec83087_7667_1_73 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec83087_7667_1_62 p) ec83087_7667_1_33) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_124 ec83087_7667_1_180) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_346 p (ec83087_7667_1_381 p)

private theorem ec83087_7667_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_124 ec83087_7667_1_180) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_419 p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules_q842 Bool.false (ec83087_7667_1_62 p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules_q842 (ec83087_7667_1_16 p) ec83087_7667_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven_q842 (nat_lit 150))).1)

private theorem ec83087_7667_1_421 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real ec83087_7667_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec83087_7667_1_26 ec83087_7667_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_182 ec83087_7667_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_390 p (ec83087_7667_1_330 p)

private theorem ec83087_7667_1_422 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_182 ec83087_7667_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_421 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

private theorem ec83087_7667_1_423 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 13107199999)) ec83087_7667_1_204) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_204 Bool.true (nat_lit 13107199999) (ec83087_7667_1_420 p)

private theorem ec83087_7667_1_424 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.mul (Nat.succ (nat_lit 257698037759999999)) ec83087_7667_1_203) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_256 p ec83087_7667_1_203 Bool.false (nat_lit 257698037759999999) (ec83087_7667_1_422 p)

private theorem ec83087_7667_1_425 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_208 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_205 ec83087_7667_1_208) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_205 ec83087_7667_1_208 Bool.true Bool.true (ec83087_7667_1_423 p)

private theorem ec83087_7667_1_426 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_206 ec83087_7667_1_213) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_206 ec83087_7667_1_213 Bool.false Bool.false (ec83087_7667_1_424 p)

private theorem ec83087_7667_1_427 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_197 ec83087_7667_1_170) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_296 p (ec83087_7667_1_408 p)

private theorem ec83087_7667_1_428 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_171 ec83087_7667_1_190) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_410 p (ec83087_7667_1_360 p)

private theorem ec83087_7667_1_429 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_173 ec83087_7667_1_187) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_403 p (ec83087_7667_1_378 p)

private theorem ec83087_7667_1_430 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_181 ec83087_7667_1_175) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_384 p (ec83087_7667_1_400 p)

private theorem ec83087_7667_1_431 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_194 ec83087_7667_1_216) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_313 p (ec83087_7667_1_427 p)

private theorem ec83087_7667_1_432 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_229 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_228 ec83087_7667_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_228 ec83087_7667_1_229 Bool.false Bool.false (ec83087_7667_1_431 p)

private theorem ec83087_7667_1_433 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_166 ec83087_7667_1_219) (Bool.or Bool.true Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_418 p (ec83087_7667_1_374 p)

private theorem ec83087_7667_1_434 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_185 ec83087_7667_1_217) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_387 p (ec83087_7667_1_411 p)

private theorem ec83087_7667_1_435 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_205 ec83087_7667_1_208) (Bool.or Bool.true Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_425 p (ec83087_7667_1_414 p)

private theorem ec83087_7667_1_436 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_179 ec83087_7667_1_214) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_397 p (ec83087_7667_1_428 p)

private theorem ec83087_7667_1_437 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_176 ec83087_7667_1_212) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_391 p (ec83087_7667_1_430 p)

private theorem ec83087_7667_1_438 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_233 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_223 ec83087_7667_1_233) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_223 ec83087_7667_1_233 Bool.false Bool.true (ec83087_7667_1_436 p)

private theorem ec83087_7667_1_439 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_222 ec83087_7667_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_222 ec83087_7667_1_226 Bool.false Bool.false (ec83087_7667_1_437 p)

private theorem ec83087_7667_1_440 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_202 ec83087_7667_1_224) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_278 p (ec83087_7667_1_435 p)

private theorem ec83087_7667_1_441 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_206 ec83087_7667_1_213) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_426 p (ec83087_7667_1_429 p)

private theorem ec83087_7667_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_222 ec83087_7667_1_226) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_439 p (ec83087_7667_1_434 p)

private theorem ec83087_7667_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_228 ec83087_7667_1_229) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_432 p (ec83087_7667_1_441 p)

private theorem ec83087_7667_1_444 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) ec83087_7667_1_257 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_241 ec83087_7667_1_257) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_248 p ec83087_7667_1_241 ec83087_7667_1_257 Bool.false Bool.true (ec83087_7667_1_443 p)

private theorem ec83087_7667_1_445 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_223 ec83087_7667_1_233) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_438 p (ec83087_7667_1_440 p)

private theorem ec83087_7667_1_446 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec83087_7667_1_246 p) (Nat.add ec83087_7667_1_241 ec83087_7667_1_257) (Bool.or Bool.false Bool.true) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ ec83087_7667_1_444 p (ec83087_7667_1_445 p)

private theorem ec83087_7667_1_447 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), Not (@LE.le Real Real.instLE (ec83087_7667_1_83 p) (ec83087_7667_1_82 p)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (h : Not (@LE.le Real Real.instLE (ec83087_7667_1_83 p) (ec83087_7667_1_82 p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 82583577637688443344) ec83087_7667_1_95 (ec83087_7667_1_242 p) (Nat.add ec83087_7667_1_258 ec83087_7667_1_259) (ec83087_7667_1_248 p ec83087_7667_1_258 ec83087_7667_1_259 Bool.true Bool.true (ec83087_7667_1_248 p ec83087_7667_1_234 ec83087_7667_1_239 Bool.true Bool.false (ec83087_7667_1_248 p ec83087_7667_1_192 ec83087_7667_1_227 Bool.true Bool.true (ec83087_7667_1_248 p ec83087_7667_1_167 ec83087_7667_1_107 Bool.true Bool.true (ec83087_7667_1_406 p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.false (ec83087_7667_1_84 p) (ec83087_7667_1_86 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec83087_7667_1_83 p) (ec83087_7667_1_82 p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7667_1_61 p) (ec83087_7667_1_84 p) ((ec83087_7667_1_57 p).2.1 ((ec83087_7667_1_43 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec83087_7667_1_65 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec83087_7667_1_69 p) (ec83087_7667_1_7 p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec83087_7667_1_84 p) (ec83087_7667_1_61 p) (ec83087_7667_1_164 p))))) (ec83087_7667_1_373 p)) (ec83087_7667_1_433 p)) (ec83087_7667_1_442 p)) (ec83087_7667_1_446 p)) ((by decide +kernel))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Existence of a padding list supporting repairs that leave no trace
modulo the auxiliary prime. The list repeats the box at scale `L`, which
can be chosen to lie on the expansion grid. -/
theorem exists_pad_q842_oai (p : Params) (P : PacketSys (G p.s ℤ))
    (hP : P.Strong p.σ.a p.q) {L : ℝ} (hL : p.X ^ 100 ≤ L) (hL' : L ≤ p.X ^ 101) :
    Nonempty (Pad p P L) := by
  let σ := 1 / p.X ^ 80
  obtain ⟨m, ν, hm₀, hν₀, hm, fit⟩ : ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧
      (m : ℝ) ≤ 12 * (p.s : ℝ) ^ 2 / σ ^ 2 ∧ Fits p.s p.σ.a σ p.q m ν := by
    apply choose_parameters_q842 <;> first
                                  | exact
                                      (@Classical.byContradiction (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p)) fun (h : Not (@LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1)
    (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (Nat.add (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))) Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (Nat.mul (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe_q842 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 2))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (nat_lit 1)))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc
    (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast
    (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))))) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.mul (Nat.succ (nat_lit 9999999997)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))))
    (nat_lit 1)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) Bool.true Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p))
    (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1))) Bool.true (nat_lit 9999999997) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
    (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real
    (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat
    (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat
    (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008)
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe_q842 (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.ABC.Effective.Params.s p) h).1))) ((by decide +kernel)))
                                  | exact
                                      (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7)
    (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat
    (nat_lit 7) (instOfNatNat (nat_lit 7))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt_q842 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))))) h))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Scale.S
    (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid)))
    (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (Nat.add (Nat.mul (Nat.succ (nat_lit 9999999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8)))))))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat
    (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))))) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))) (Nat.mul (Nat.succ (nat_lit 9999999999)) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1)))) (Nat.add (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)))) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat
    (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1))) Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons
    (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))))) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up
    (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))))
    (Nat.mul (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004)
    (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (nat_lit 1)) (nat_lit 10000000000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 40000000004)))) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real
    (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 40000000004)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat
    (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HPow.hPow Real Nat Real
    (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (nat_lit 10000000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))))))) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).1) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Scale.S (OAI.NumberTheory.ABC.Effective.Params.σ p)) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.s p)) (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.2.2.2.2.2.1))))) ((by decide +kernel)))
                                  | exact
                                      (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_7351_1g2_317 p) ec83087_7351_1g2_312) (ec83087_7351_1g2_541 p))
                                  | exact
                                      (@Classical.byContradiction (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))) fun (h : Not (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (Nat.add (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (Nat.add (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1))) (Nat.add (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0)) Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (Real.exp (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.exp_false_q842 (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@Nat.cast Real Real.instNatCast (OAI.NumberTheory.ABC.Effective.Params.k p)) (@OfNat.ofNat Nat (nat_lit 10000) (instOfNatNat (nat_lit 10000))))).1 (OAI.NumberTheory.ABC.Effective.Params.bounds_q842 p).2.2.1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)))) (OAI.NumberTheory.ABC.Effective.Params.X p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (nat_lit 1)) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p)) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.false (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))) ((by decide +kernel))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt_q842 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.false (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW_q842 (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80)))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLt_q842 (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 80) (instOfNatNat (nat_lit 80))))) h)))))))) ((by decide +kernel)))
                                  | exact
                                      (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_7351_1g4_104 p) (ec83087_7351_1g4_199 p)) (ec83087_7351_1g4_612_q842 p))
                                  | exact
                                      (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_7351_1g5_73 p) (ec83087_7351_1g5_107 p)) (ec83087_7351_1g5_536 p))
  have : NeZero m := ⟨hm₀.ne'⟩
  have : NeZero ν := ⟨hν₀.ne'⟩
  exact ⟨{
    I := Box p.s L × _root_.OAI.NumberTheory.ABC.Transport.Hermite.Slot m ν
    box := Prod.fst
    even := EvenFibers.fst_q842
    log_card := card_q842 hL hm fit hL' hm₀ hν₀
    match_small hx := match_mono (initial_match_q842 hL hx) (by 
                                                             exact (by rename_i ec_h0 ec_h1; exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec83087_7667_1_83 p) (ec83087_7667_1_82 p)) (ec83087_7667_1_447 p))))
    repair ℓ := repair_q842 hL hm fit hP ℓ
  }⟩

end OAI.NumberTheory.ABC.Effective.Fold
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.exists_pad_q842_oai
