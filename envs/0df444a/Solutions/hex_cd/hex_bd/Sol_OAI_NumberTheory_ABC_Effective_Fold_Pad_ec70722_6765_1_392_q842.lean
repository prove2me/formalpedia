-- Prove2me | solution 1 for OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_6765_1_392_q842
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-16T01:32:43.836313+00:00
-- url     : https://prove2.me/submissions/9354f9b5-98ce-4e6c-bca9-7f38d4bb555c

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
import Definitions.hex_c9.hex_5f.Def_OAIQ842AE003
import Definitions.hex_d6.hex_3d.Def_OAIQ842AE005
import Theorems.hex_63.hex_a1.Thm_OAI_NumberTheory_ABC_Effective_Params_k_le_X_q842
import Theorems.hex_26.hex_f7.Thm_OAI_NumberTheory_ABC_Effective_Params_s_le_k_q842
import Theorems.hex_e8.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Asym_realNLe_q842
import Theorems.hex_fa.hex_8e.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_addM_q842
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
import Theorems.hex_d6.hex_99.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_K2_q842
import Theorems.hex_70.hex_23.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kpower_q842
import Theorems.hex_ad.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_Kproduct_q842
import Theorems.hex_73.hex_ce.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_enclose_q842
import Theorems.hex_31.hex_65.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_left_q842
import Theorems.hex_ec.hex_75.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_liftUnit_q842
import Theorems.hex_07.hex_8f.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_linear_q842
import Theorems.hex_98.hex_2d.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_logTwo_q842
import Theorems.hex_55.hex_1c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_nat_q842
import Theorems.hex_b5.hex_31.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_one_q842
import Theorems.hex_e6.hex_da.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_Scale_pow_q842
import Theorems.hex_b3.hex_95.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_compareEq_q842
import Theorems.hex_41.hex_d0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_inv_rules_q842
import Theorems.hex_1e.hex_cb.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_mul_rules_q842
import Theorems.hex_b0.hex_44.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_npowLit_q842
import Theorems.hex_b7.hex_de.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_one_rule_q842
import Theorems.hex_7d.hex_b7.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_chainSW_q842
import Theorems.hex_26.hex_c0.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLe_q842
import Theorems.hex_b2.hex_5c.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_liftLt_q842

section
-- module Solutions.OAIQ842AE.ABC_Effective_Fold_ElementaryMove
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The folded elementary move

Our padding approach to §9 is described at `Fold.Encoding`. Here we
show that the foldable-ride requirement with that encoding permits elementary
moves (`Pad.canMove`).
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Effective.Fold.Pad
open ABC.Transport ABC.Decoder
open Hermite Real

variable {p : Params} {P : PacketSys (G p.s ℤ)} {L : ℝ}
  {σ : ℝ} {m ν : ℕ}

private theorem ec70722_1642_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 543506214516) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 543506214516) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 543506214516) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)

private theorem ec70722_1642_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_1642_1_270 p σ m)

private theorem ec70722_1642_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_92 (ec70722_1642_1_263 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_92 (ec70722_1642_1_6 σ) (ec70722_1642_1_263 p σ m) (ec70722_1642_1_268 p σ m)

private theorem ec70722_1642_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_91 (ec70722_1642_1_262 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_91 (ec70722_1642_1_31 p) (ec70722_1642_1_262 p σ m) (ec70722_1642_1_286 p σ m)

private theorem ec70722_1642_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_90 (ec70722_1642_1_261 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_90 (ec70722_1642_1_15 p) (ec70722_1642_1_261 p σ m) (ec70722_1642_1_287 p σ m)

private theorem ec70722_1642_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_89 (ec70722_1642_1_260 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_89 (ec70722_1642_1_64 p) (ec70722_1642_1_260 p σ m) (ec70722_1642_1_289 p σ m)

private theorem ec70722_1642_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_88 (ec70722_1642_1_256 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_88 ec70722_1642_1_9 (ec70722_1642_1_256 p σ m) (ec70722_1642_1_291 p σ m)

private theorem ec70722_1642_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_86 (ec70722_1642_1_255 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_86 (ec70722_1642_1_73 p) (ec70722_1642_1_255 p σ m) (ec70722_1642_1_295 p σ m)

private theorem ec70722_1642_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_82 (ec70722_1642_1_254 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_82 (ec70722_1642_1_57 σ) (ec70722_1642_1_254 p σ m) (ec70722_1642_1_300 p σ m)

private theorem ec70722_1642_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_81 (ec70722_1642_1_253 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_81 (ec70722_1642_1_62 p) (ec70722_1642_1_253 p σ m) (ec70722_1642_1_306 p σ m)

private theorem ec70722_1642_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_80 (ec70722_1642_1_251 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_80 (ec70722_1642_1_74 p) (ec70722_1642_1_251 p σ m) (ec70722_1642_1_311 p σ m)

private theorem ec70722_1642_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_77 (ec70722_1642_1_248 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_77 (ec70722_1642_1_56 p) (ec70722_1642_1_248 p σ m) (ec70722_1642_1_316 p σ m)

private theorem ec70722_1642_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_76 (ec70722_1642_1_246 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_76 (ec70722_1642_1_68 p) (ec70722_1642_1_246 p σ m) (ec70722_1642_1_323 p σ m)

private theorem ec70722_1642_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_75 (ec70722_1642_1_243 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_75 (ec70722_1642_1_71 σ) (ec70722_1642_1_243 p σ m) (ec70722_1642_1_334 p σ m)

private theorem ec70722_1642_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_72 (ec70722_1642_1_238 p σ m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_72 (ec70722_1642_1_96 p) (ec70722_1642_1_238 p σ m) (ec70722_1642_1_341 p σ m)

private theorem ec70722_1642_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_66 (ec70722_1642_1_231 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_66 (ec70722_1642_1_145 p σ) (ec70722_1642_1_231 p m) (ec70722_1642_1_347 p σ m)

private theorem ec70722_1642_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_54 (ec70722_1642_1_227 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_11) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_11 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_54 ec70722_1642_1_11 (ec70722_1642_1_227 p m) (ec70722_1642_1_354 p σ m)

private theorem ec70722_1642_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) (Nat.mul (nat_lit 256) ec70722_1642_1_133) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_279 p σ m ec70722_1642_1_11 ec70722_1642_1_133 (nat_lit 256) (ec70722_1642_1_359 p σ m)

private theorem ec70722_1642_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11)) (Nat.mul (nat_lit 10) ec70722_1642_1_132) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_11 ec70722_1642_1_132 (nat_lit 10) (ec70722_1642_1_358 p σ m)

private theorem ec70722_1642_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_49) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_49 (ec70722_1642_1_223 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_49 ec70722_1642_1_14 (ec70722_1642_1_223 p m) (ec70722_1642_1_357 p σ m)

private theorem ec70722_1642_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_14 ec70722_1642_1_130 → @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) ec70722_1642_1_14 ec70722_1642_1_134 ec70722_1642_1_130 (ec70722_1642_1_363 p σ m)

private theorem ec70722_1642_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_47 (ec70722_1642_1_210 p m) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_1642_1_94 ec70722_1642_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_266 p σ m ec70722_1642_1_47 ec70722_1642_1_8 (ec70722_1642_1_210 p m) (ec70722_1642_1_366 p σ m)

private theorem ec70722_1642_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_45 (ec70722_1642_1_199 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_45 (ec70722_1642_1_24 m) (ec70722_1642_1_199 p) (ec70722_1642_1_368 p σ m)

private theorem ec70722_1642_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_40 ec70722_1642_1_174 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_40 (ec70722_1642_1_85 p) ec70722_1642_1_174 (ec70722_1642_1_374 p σ m)

private theorem ec70722_1642_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_36 ec70722_1642_1_123 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_36 ec70722_1642_1_87 ec70722_1642_1_123 (ec70722_1642_1_375 p σ m)

private theorem ec70722_1642_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 ec70722_1642_1_30) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_30 ec70722_1642_1_79 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_30 ec70722_1642_1_63 ec70722_1642_1_79 (ec70722_1642_1_381 p σ m)

private theorem ec70722_1642_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_19 ec70722_1642_1_58 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_19 ec70722_1642_1_16 ec70722_1642_1_58 (ec70722_1642_1_385 p σ m)

private theorem ec70722_1642_1_390 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63)) (Nat.mul (nat_lit 594) ec70722_1642_1_112) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_63 ec70722_1642_1_112 (nat_lit 594) (ec70722_1642_1_384 p σ m)

private theorem ec70722_1642_1_395 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m) ec70722_1642_1_5 ec70722_1642_1_35 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_267 p σ m ec70722_1642_1_5 ec70722_1642_1_25 ec70722_1642_1_35 (ec70722_1642_1_388 p σ m)

private theorem ec70722_1642_1_399 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_135 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_275 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) ec70722_1642_1_117 ec70722_1642_1_135 (ec70722_1642_1_390 p σ m)

private theorem ec70722_1642_1_403 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 543506214516) ec70722_1642_1_94 (ec70722_1642_1_264 p σ m)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_1642_1_94 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_269 p σ m (nat_lit 1) ec70722_1642_1_13 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 543506214516)) (ec70722_1642_1_395 p σ m)

private theorem ec70722_1642_1_412 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_13)) (Nat.mul (nat_lit 10) ec70722_1642_1_99) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_272 p σ m ec70722_1642_1_13 ec70722_1642_1_99 (nat_lit 10) (ec70722_1642_1_403 p σ m)

private theorem ec70722_1642_1_420 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_1642_1_14) ec70722_1642_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_1642_1_270 p σ m) ec70722_1642_1_26 ec70722_1642_1_14 ec70722_1642_1_102 ec70722_1642_1_131 (ec70722_1642_1_412 p σ m)

private theorem ec70722_1642_1_442 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_14 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_367 p σ m (ec70722_1642_1_364 p σ m)

private theorem ec70722_1642_1_443 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_134 ec70722_1642_1_130) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_442 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.false (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

private theorem ec70722_1642_1_450 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_1642_1_63) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_1642_1_11) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_399 p σ m (ec70722_1642_1_362 p σ m)

private theorem ec70722_1642_1_451 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_117 ec70722_1642_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_450 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

private theorem ec70722_1642_1_454 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14)) (Nat.add ec70722_1642_1_102 ec70722_1642_1_131) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_420 p σ m (ec70722_1642_1_365 p σ m)

private theorem ec70722_1642_1_455 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_1642_1_270 p σ m) ec70722_1642_1_8 ec70722_1642_1_129 → @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_278 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) ec70722_1642_1_8 ec70722_1642_1_180 ec70722_1642_1_129 (ec70722_1642_1_454 p σ m)

private theorem ec70722_1642_1_478 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), @Eq Real ec70722_1642_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_1642_1_26 ec70722_1642_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_455 p σ m (ec70722_1642_1_369 p σ m)

private theorem ec70722_1642_1_479 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_1642_1_270 p σ m) (Nat.add ec70722_1642_1_180 ec70722_1642_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (m : Nat) ↦ ec70722_1642_1_478 p σ m (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.false (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

variable (b : Pad p P L) (str : P.Strong p.σ.a p.q)
  (fit : Fits p.s p.σ.a σ p.q m ν) (A : Affordable p m ν)
include str fit A

local notation "moveCost(" t ")" => labelCost (cost m ν t) (p.q * p.X ^ 600)

omit fit A

omit str in
private theorem ec70722_6765_1_11 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)

omit str in
private theorem ec70722_6765_1_33 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) σ → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_20 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) σ → @LT.lt Real Real.instLT (ec70722_6765_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT σ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_20 p) → @LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT σ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (ec70722_6765_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) σ → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_20 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) σ → @LE.le Real Real.instLE (ec70722_6765_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE σ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_20 p) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE σ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec70722_6765_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) σ → @LE.le Real Real.instLE σ (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_20 p) → @LE.le Real Real.instLE (ec70722_6765_1_20 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_20 p)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_20 p)))))))))))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules_q842 Bool.true σ (ec70722_6765_1_20 p)

omit str in
private theorem ec70722_6765_1_43 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_6765_1_21 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.H p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.H p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.H p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21 ((by decide +kernel))).2

omit str in
private theorem ec70722_6765_1_44 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_17)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_17)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_6765_1_17 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_17) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_6765_1_11 p ec70722_6765_1_17 ((by decide +kernel))).2

omit str in
private theorem ec70722_6765_1_45 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec70722_6765_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ABC.Effective.Params.X p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (OAI.NumberTheory.ABC.Effective.Params.X p) → @LE.le Real Real.instLE (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) ec70722_6765_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_6765_1_11 p ec70722_6765_1_22 ((by decide +kernel))).2

omit str in
private theorem ec70722_6765_1_52 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec70722_6765_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ @LE.le.trans Real Real.instPreorder (ec70722_6765_1_16 p) (ec70722_6765_1_7 (OAI.NumberTheory.ABC.Effective.Params.k p)) (OAI.NumberTheory.ABC.Effective.Params.X p) (OAI.NumberTheory.ABC.Effective.Params.s_le_k_q842 p) (OAI.NumberTheory.ABC.Effective.Params.k_le_X_q842 p)

omit str in
private theorem ec70722_6765_1_65 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec70722_6765_1_53 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec70722_6765_1_53 p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_53 p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec70722_6765_1_53 p))) (And (@LT.lt Real Real.instLT (ec70722_6765_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec70722_6765_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec70722_6765_1_53 p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec70722_6765_1_53 p))) (@LE.le Real Real.instLE (ec70722_6765_1_53 p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec70722_6765_1_53 p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules_q842 Bool.true (ec70722_6765_1_53 p)

omit str in
private theorem ec70722_6765_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) ec70722_6765_1_55 ec70722_6765_1_18) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) Bool.false (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 10) ec70722_6765_1_18) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (nat_lit 1) ec70722_6765_1_18) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.pow_q842 ec70722_6765_1_55 ec70722_6765_1_18 (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat_q842 (nat_lit 10))

omit str in
private theorem ec70722_6765_1_114 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104

omit str in
private theorem ec70722_6765_1_118 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 ec70722_6765_1_15 ec70722_6765_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104

omit str in
private theorem ec70722_6765_1_119 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_15 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104

omit str in
private theorem ec70722_6765_1_146 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (nat_lit 0) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (ec70722_6765_1_79 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.coeff (nat_lit 1) (ec70722_6765_1_67 p))) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 (ec70722_6765_1_79 p) (ec70722_6765_1_67 p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left_q842 ec70722_6765_1_23 (ec70722_6765_1_67 p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one_q842)

omit str in
private theorem ec70722_6765_1_182 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 ec70722_6765_1_4 ec70722_6765_1_40 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 ec70722_6765_1_4 ec70722_6765_1_80 ec70722_6765_1_40 ec70722_6765_1_118

omit str in
private theorem ec70722_6765_1_214 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full_q842 (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)

omit str in
private theorem ec70722_6765_1_216 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM_q842 (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)

omit str in
private theorem ec70722_6765_1_217 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 d) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP_q842 (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)

omit str in
private theorem ec70722_6765_1_218 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 116662960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 116662960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 116662960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) d t :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail_q842 (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)

omit str in
private theorem ec70722_6765_1_219 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_220 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_221 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_222 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_223 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_224 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_225 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ n) k) s :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_226 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_227 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 (ec70722_6765_1_215 p σ)

omit str in
private theorem ec70722_6765_1_230 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_80 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT_q842 (nat_lit 40000000004) ec70722_6765_1_15 ec70722_6765_1_104 (Nat.add ec70722_6765_1_42 ec70722_6765_1_58) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_80 (nat_lit 0) (ec70722_6765_1_25 ec70722_6765_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP_q842 ec70722_6765_1_116) (ec70722_6765_1_114 ec70722_6765_1_4 ec70722_6765_1_80 ec70722_6765_1_40 ec70722_6765_1_118) (nat_lit 0) ((by decide +kernel)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum_q842 ec70722_6765_1_116 ec70722_6765_1_42 ec70722_6765_1_58 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul_q842 ec70722_6765_1_116 ec70722_6765_1_38 Bool.true (nat_lit 9999999999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT_q842 ec70722_6765_1_116 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_23 (nat_lit 0) ec70722_6765_1_27 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 ec70722_6765_1_116) (ec70722_6765_1_119 (nat_lit 1) ec70722_6765_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_6765_1_182) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_q842 ec70722_6765_1_116 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec70722_6765_1_23) ec70722_6765_1_80 ec70722_6765_1_35 ec70722_6765_1_37 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM_q842 ec70722_6765_1_116 ec70722_6765_1_23 ec70722_6765_1_29 (nat_lit 10000000000) (ec70722_6765_1_114 (nat_lit 1) ec70722_6765_1_23 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004)) ec70722_6765_1_182)) (ec70722_6765_1_119 ec70722_6765_1_4 ec70722_6765_1_80 ec70722_6765_1_40 ec70722_6765_1_118) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_6765_1_80 ec70722_6765_1_23 Bool.false (nat_lit 10000000000) (nat_lit 0) ec70722_6765_1_74)))

omit str in
private theorem ec70722_6765_1_231 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_16 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_80 (ec70722_6765_1_16 p) ec70722_6765_1_230 (OAI.NumberTheory.ABC.Effective.Params.s_lo p)

omit str in
private theorem ec70722_6765_1_232 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.ABC.Effective.Params.X p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_6765_1_231 p) (ec70722_6765_1_52 p)

omit str in
private theorem ec70722_6765_1_233 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.H p) ec70722_6765_1_21) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ (ec70722_6765_1_43 p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_56 p) (OAI.NumberTheory.ABC.Effective.Params.H p) ((ec70722_6765_1_45 p).1 (ec70722_6765_1_232 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (OAI.NumberTheory.ABC.Effective.Params.H p) (ec70722_6765_1_56 p) (OAI.NumberTheory.ABC.Effective.Params.H_eq p)))

omit str in
private theorem ec70722_6765_1_234 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_79 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_67 p) (ec70722_6765_1_79 p) ((ec70722_6765_1_65 p).2.1 ((ec70722_6765_1_44 p).1 (ec70722_6765_1_232 p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe_q842 (ec70722_6765_1_79 p) (ec70722_6765_1_67 p) (ec70722_6765_1_146 p))

omit str in
private theorem ec70722_6765_1_235 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_82 (ec70722_6765_1_209 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_82 ec70722_6765_1_9 (ec70722_6765_1_209 p σ) (ec70722_6765_1_214 p σ)

omit str in
private theorem ec70722_6765_1_236 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_78 (ec70722_6765_1_208 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_78 ec70722_6765_1_8 (ec70722_6765_1_208 p σ) (ec70722_6765_1_235 p σ)

omit str in
private theorem ec70722_6765_1_237 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) σ (ec70722_6765_1_20 p)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ (ec70722_6765_1_33 p σ).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_79 p) σ (ec70722_6765_1_234 p) hσ) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW_q842 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec70722_6765_1_57 p) (ec70722_6765_1_20 p) (ec70722_6765_1_233 p) (OAI.NumberTheory.ABC.Effective.Params.q_lo p))

omit str in
private theorem ec70722_6765_1_238 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_77 (ec70722_6765_1_207 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_77 (ec70722_6765_1_81 p) (ec70722_6765_1_207 p σ) (ec70722_6765_1_236 p σ)

omit str in
private theorem ec70722_6765_1_239 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_75 (ec70722_6765_1_205 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_75 ec70722_6765_1_83 (ec70722_6765_1_205 p σ) (ec70722_6765_1_238 p σ)

omit str in
private theorem ec70722_6765_1_240 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_73 (ec70722_6765_1_202 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_73 (ec70722_6765_1_64 p) (ec70722_6765_1_202 p σ) (ec70722_6765_1_239 p σ)

omit str in
private theorem ec70722_6765_1_241 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_72 (ec70722_6765_1_200 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_72 (ec70722_6765_1_70 p) (ec70722_6765_1_200 p σ) (ec70722_6765_1_240 p σ)

omit str in
private theorem ec70722_6765_1_242 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_71 (ec70722_6765_1_196 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_71 (ec70722_6765_1_32 p) (ec70722_6765_1_196 p σ) (ec70722_6765_1_241 p σ)

omit str in
private theorem ec70722_6765_1_243 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_32 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_71) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_71 (ec70722_6765_1_32 p) (ec70722_6765_1_196 p σ) (ec70722_6765_1_241 p σ)

omit str in
private theorem ec70722_6765_1_244 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_32 p)) (Nat.mul (nat_lit 3) ec70722_6765_1_125) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_220 p σ (ec70722_6765_1_32 p) ec70722_6765_1_125 (nat_lit 3) (ec70722_6765_1_243 p σ)

omit str in
private theorem ec70722_6765_1_245 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_13 p) ec70722_6765_1_109 → @LE.le Real Real.instLE (ec70722_6765_1_32 p) (ec70722_6765_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_126 ec70722_6765_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_226 p σ (ec70722_6765_1_32 p) (ec70722_6765_1_13 p) ec70722_6765_1_126 ec70722_6765_1_109 (ec70722_6765_1_216 p σ ec70722_6765_1_71 (ec70722_6765_1_32 p) (ec70722_6765_1_196 p σ) (ec70722_6765_1_241 p σ))

omit str in
private theorem ec70722_6765_1_246 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_69 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_68 (ec70722_6765_1_69 p) (ec70722_6765_1_192 p σ) (ec70722_6765_1_242 p σ)

omit str in
private theorem ec70722_6765_1_247 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_68 (ec70722_6765_1_192 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_68 (ec70722_6765_1_69 p) (ec70722_6765_1_192 p σ) (ec70722_6765_1_242 p σ)

omit str in
private theorem ec70722_6765_1_248 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_68) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_68 (ec70722_6765_1_69 p) (ec70722_6765_1_192 p σ) (ec70722_6765_1_242 p σ)

omit str in
private theorem ec70722_6765_1_249 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real ec70722_6765_1_83 ec70722_6765_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_137 ec70722_6765_1_132) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ ec70722_6765_1_8 ec70722_6765_1_83 ec70722_6765_1_137 ec70722_6765_1_132 (ec70722_6765_1_216 p σ ec70722_6765_1_78 ec70722_6765_1_8 (ec70722_6765_1_208 p σ) (ec70722_6765_1_235 p σ)) (ec70722_6765_1_217 p σ ec70722_6765_1_75 ec70722_6765_1_83 (ec70722_6765_1_205 p σ) (ec70722_6765_1_238 p σ))

omit str in
private theorem ec70722_6765_1_250 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_137 ec70722_6765_1_132) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_249 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit_q842 Bool.true ec70722_6765_1_80 Bool.false (nat_lit 10000000000) (nat_lit 1) ec70722_6765_1_74)

omit str in
private theorem ec70722_6765_1_251 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_32 p)) ec70722_6765_1_129 → @Eq Real (ec70722_6765_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_124 ec70722_6765_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_221 p σ (ec70722_6765_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_32 p)) ec70722_6765_1_124 ec70722_6765_1_129 (ec70722_6765_1_246 p σ)

omit str in
private theorem ec70722_6765_1_252 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 318335)) ec70722_6765_1_179) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_179 Bool.false (nat_lit 318335) (ec70722_6765_1_250 p σ)

omit str in
private theorem ec70722_6765_1_253 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_31 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_63 (ec70722_6765_1_31 p) (ec70722_6765_1_191 p σ) (ec70722_6765_1_247 p σ)

omit str in
private theorem ec70722_6765_1_254 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_63 (ec70722_6765_1_191 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_63 (ec70722_6765_1_31 p) (ec70722_6765_1_191 p σ) (ec70722_6765_1_247 p σ)

omit str in
private theorem ec70722_6765_1_255 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_31 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_63) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_63 (ec70722_6765_1_31 p) (ec70722_6765_1_191 p σ) (ec70722_6765_1_247 p σ)

omit str in
private theorem ec70722_6765_1_256 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_54 (ec70722_6765_1_189 p σ) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_54 (ec70722_6765_1_1 σ) (ec70722_6765_1_189 p σ) (ec70722_6765_1_254 p σ)

omit str in
private theorem ec70722_6765_1_257 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_1 σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_54 (ec70722_6765_1_1 σ) (ec70722_6765_1_189 p σ) (ec70722_6765_1_254 p σ)

omit str in
private theorem ec70722_6765_1_258 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_1 σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_54) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_54 (ec70722_6765_1_1 σ) (ec70722_6765_1_189 p σ) (ec70722_6765_1_254 p σ)

omit str in
private theorem ec70722_6765_1_259 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_188 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_180 ec70722_6765_1_188) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_180 ec70722_6765_1_188 Bool.false Bool.false (ec70722_6765_1_252 p σ)

omit str in
private theorem ec70722_6765_1_260 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_31 p)) ec70722_6765_1_120 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p))) (Nat.add ec70722_6765_1_115 ec70722_6765_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_219 p σ (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p) ec70722_6765_1_115 ec70722_6765_1_120 (ec70722_6765_1_257 p σ)

omit str in
private theorem ec70722_6765_1_261 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_49 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_51 (ec70722_6765_1_49 p σ) (ec70722_6765_1_181 p) (ec70722_6765_1_256 p σ)

omit str in
private theorem ec70722_6765_1_262 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_49 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_51) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_51 (ec70722_6765_1_49 p σ) (ec70722_6765_1_181 p) (ec70722_6765_1_256 p σ)

omit str in
private theorem ec70722_6765_1_263 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_51 (ec70722_6765_1_181 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_51 (ec70722_6765_1_49 p σ) (ec70722_6765_1_181 p) (ec70722_6765_1_256 p σ)

omit str in
private theorem ec70722_6765_1_264 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_81 p) (ec70722_6765_1_70 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_127 ec70722_6765_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (ec70722_6765_1_70 p) (ec70722_6765_1_81 p) ec70722_6765_1_127 ec70722_6765_1_135 (ec70722_6765_1_216 p σ ec70722_6765_1_72 (ec70722_6765_1_70 p) (ec70722_6765_1_200 p σ) (ec70722_6765_1_240 p σ)) (ec70722_6765_1_217 p σ ec70722_6765_1_77 (ec70722_6765_1_81 p) (ec70722_6765_1_207 p σ) (ec70722_6765_1_236 p σ))

omit str in
private theorem ec70722_6765_1_265 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_69 p) ec70722_6765_1_123 → @LT.lt Real Real.instLT (ec70722_6765_1_49 p σ) (ec70722_6765_1_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_111 ec70722_6765_1_123) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_227 p σ (ec70722_6765_1_49 p σ) (ec70722_6765_1_69 p) ec70722_6765_1_111 ec70722_6765_1_123 (ec70722_6765_1_262 p σ)

omit str in
private theorem ec70722_6765_1_266 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_13 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_50 (ec70722_6765_1_13 p) (ec70722_6765_1_178 p) (ec70722_6765_1_263 p σ)

omit str in
private theorem ec70722_6765_1_267 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_13 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_50) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_50 (ec70722_6765_1_13 p) (ec70722_6765_1_178 p) (ec70722_6765_1_263 p σ)

omit str in
private theorem ec70722_6765_1_268 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_50 (ec70722_6765_1_178 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_50 (ec70722_6765_1_13 p) (ec70722_6765_1_178 p) (ec70722_6765_1_263 p σ)

omit str in
private theorem ec70722_6765_1_269 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_127 ec70722_6765_1_135) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_264 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.true (ec70722_6765_1_79 p) (ec70722_6765_1_67 p) (ec70722_6765_1_146 p))

omit str in
private theorem ec70722_6765_1_270 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec70722_6765_1_13 p))) (Nat.mul (nat_lit 1000) ec70722_6765_1_108) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_223 p σ (ec70722_6765_1_13 p) ec70722_6765_1_108 (nat_lit 1000) (ec70722_6765_1_267 p σ)

omit str in
private theorem ec70722_6765_1_271 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 510) (ec70722_6765_1_13 p)) (Nat.mul (nat_lit 510) ec70722_6765_1_109) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_220 p σ (ec70722_6765_1_13 p) ec70722_6765_1_109 (nat_lit 510) (ec70722_6765_1_266 p σ)

omit str in
private theorem ec70722_6765_1_272 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_47 (ec70722_6765_1_61 p) (ec70722_6765_1_153 p) (ec70722_6765_1_268 p σ)

omit str in
private theorem ec70722_6765_1_273 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_47 (ec70722_6765_1_153 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_47 (ec70722_6765_1_61 p) (ec70722_6765_1_153 p) (ec70722_6765_1_268 p σ)

omit str in
private theorem ec70722_6765_1_274 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_61 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_47) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_47 (ec70722_6765_1_61 p) (ec70722_6765_1_153 p) (ec70722_6765_1_268 p σ)

omit str in
private theorem ec70722_6765_1_275 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_176) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_176 Bool.false (nat_lit 127) (ec70722_6765_1_269 p σ)

omit str in
private theorem ec70722_6765_1_276 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_61 p) ec70722_6765_1_107 → @Eq Real (ec70722_6765_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec70722_6765_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_112 ec70722_6765_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec70722_6765_1_13 p)) (ec70722_6765_1_61 p) ec70722_6765_1_112 ec70722_6765_1_107 (ec70722_6765_1_270 p σ)

omit str in
private theorem ec70722_6765_1_277 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_14 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_39 (ec70722_6765_1_14 p) (ec70722_6765_1_144 p) (ec70722_6765_1_273 p σ)

omit str in
private theorem ec70722_6765_1_278 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_39 (ec70722_6765_1_144 p) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_39 (ec70722_6765_1_14 p) (ec70722_6765_1_144 p) (ec70722_6765_1_273 p σ)

omit str in
private theorem ec70722_6765_1_279 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_14 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_39) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_39 (ec70722_6765_1_14 p) (ec70722_6765_1_144 p) (ec70722_6765_1_273 p σ)

omit str in
private theorem ec70722_6765_1_280 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_14 p) ec70722_6765_1_103 → @Eq Real (ec70722_6765_1_14 p) (ec70722_6765_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_106 ec70722_6765_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (ec70722_6765_1_61 p) (ec70722_6765_1_14 p) ec70722_6765_1_106 ec70722_6765_1_103 (ec70722_6765_1_274 p σ)

omit str in
private theorem ec70722_6765_1_281 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE ec70722_6765_1_83 (ec70722_6765_1_32 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_133 ec70722_6765_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_226 p σ ec70722_6765_1_83 (ec70722_6765_1_32 p) ec70722_6765_1_133 ec70722_6765_1_125 (ec70722_6765_1_216 p σ ec70722_6765_1_75 ec70722_6765_1_83 (ec70722_6765_1_205 p σ) (ec70722_6765_1_238 p σ)) (ec70722_6765_1_243 p σ)

omit str in
private theorem ec70722_6765_1_282 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_14 p))) (Nat.mul (nat_lit 3) ec70722_6765_1_102) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_223 p σ (ec70722_6765_1_14 p) ec70722_6765_1_102 (nat_lit 3) (ec70722_6765_1_277 p σ)

omit str in
private theorem ec70722_6765_1_283 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (ec70722_6765_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_36 (ec70722_6765_1_60 p) ec70722_6765_1_122 (ec70722_6765_1_278 p σ)

omit str in
private theorem ec70722_6765_1_284 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_36 ec70722_6765_1_122 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_36 (ec70722_6765_1_60 p) ec70722_6765_1_122 (ec70722_6765_1_278 p σ)

omit str in
private theorem ec70722_6765_1_285 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_60 p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_36) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_36 (ec70722_6765_1_60 p) ec70722_6765_1_122 (ec70722_6765_1_278 p σ)

omit str in
private theorem ec70722_6765_1_286 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_70 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_64 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_130 ec70722_6765_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec70722_6765_1_64 p)) (ec70722_6765_1_70 p) ec70722_6765_1_130 ec70722_6765_1_128 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM_q842 (ec70722_6765_1_215 p σ) (ec70722_6765_1_64 p) ec70722_6765_1_130 (ec70722_6765_1_217 p σ ec70722_6765_1_73 (ec70722_6765_1_64 p) (ec70722_6765_1_202 p σ) (ec70722_6765_1_239 p σ))) (ec70722_6765_1_217 p σ ec70722_6765_1_72 (ec70722_6765_1_70 p) (ec70722_6765_1_200 p σ) (ec70722_6765_1_240 p σ))

omit str in
private theorem ec70722_6765_1_287 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_130 ec70722_6765_1_128) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_286 p σ (ec70722_6765_1_65 p).1

omit str in
private theorem ec70722_6765_1_288 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) ec70722_6765_1_62 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_28 ec70722_6765_1_62 ec70722_6765_1_76 (ec70722_6765_1_284 p σ)

omit str in
private theorem ec70722_6765_1_289 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_6765_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_28) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_28 ec70722_6765_1_62 ec70722_6765_1_76 (ec70722_6765_1_284 p σ)

omit str in
private theorem ec70722_6765_1_290 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_28 ec70722_6765_1_76 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_28 ec70722_6765_1_62 ec70722_6765_1_76 (ec70722_6765_1_284 p σ)

omit str in
private theorem ec70722_6765_1_291 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_60 p) ec70722_6765_1_100 → @Eq Real (ec70722_6765_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_105 ec70722_6765_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_14 p)) (ec70722_6765_1_60 p) ec70722_6765_1_105 ec70722_6765_1_100 (ec70722_6765_1_282 p σ)

omit str in
private theorem ec70722_6765_1_292 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_31 p) ec70722_6765_1_121 → @LE.le Real Real.instLE (ec70722_6765_1_60 p) (ec70722_6765_1_31 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_99 ec70722_6765_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_226 p σ (ec70722_6765_1_60 p) (ec70722_6765_1_31 p) ec70722_6765_1_99 ec70722_6765_1_121 (ec70722_6765_1_285 p σ)

omit str in
private theorem ec70722_6765_1_293 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_133 ec70722_6765_1_125) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_281 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true ec70722_6765_1_80 (ec70722_6765_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.s_lo p) ec70722_6765_1_230)

omit str in
private theorem ec70722_6765_1_294 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (ec70722_6765_1_81 p) (ec70722_6765_1_1 σ) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_134 ec70722_6765_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_226 p σ (ec70722_6765_1_81 p) (ec70722_6765_1_1 σ) ec70722_6765_1_134 ec70722_6765_1_117 (ec70722_6765_1_216 p σ ec70722_6765_1_77 (ec70722_6765_1_81 p) (ec70722_6765_1_207 p σ) (ec70722_6765_1_236 p σ)) (ec70722_6765_1_258 p σ)

omit str in
private theorem ec70722_6765_1_295 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_172) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_172 Bool.false (nat_lit 127) (ec70722_6765_1_287 p σ)

omit str in
private theorem ec70722_6765_1_296 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_6765_1_10) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_19 ec70722_6765_1_10 ec70722_6765_1_59 (ec70722_6765_1_290 p σ)

omit str in
private theorem ec70722_6765_1_297 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) ec70722_6765_1_10 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_19) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_19 ec70722_6765_1_10 ec70722_6765_1_59 (ec70722_6765_1_290 p σ)

omit str in
private theorem ec70722_6765_1_298 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_19 ec70722_6765_1_59 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_19 ec70722_6765_1_10 ec70722_6765_1_59 (ec70722_6765_1_290 p σ)

omit str in
private theorem ec70722_6765_1_299 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_6765_1_62)) (Nat.mul (nat_lit 594) ec70722_6765_1_95) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_223 p σ ec70722_6765_1_62 ec70722_6765_1_95 (nat_lit 594) (ec70722_6765_1_289 p σ)

omit str in
private theorem ec70722_6765_1_300 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) ec70722_6765_1_9 ec70722_6765_1_139 → @Eq Real ec70722_6765_1_9 ec70722_6765_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_95 ec70722_6765_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ ec70722_6765_1_62 ec70722_6765_1_9 ec70722_6765_1_95 ec70722_6765_1_139 (ec70722_6765_1_289 p σ)

omit str in
private theorem ec70722_6765_1_301 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 318335)) ec70722_6765_1_173) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_173 Bool.false (nat_lit 318335) (ec70722_6765_1_293 p σ)

omit str in
private theorem ec70722_6765_1_302 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) ec70722_6765_1_2 ec70722_6765_1_34 :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_218 p σ ec70722_6765_1_2 ec70722_6765_1_23 ec70722_6765_1_34 (ec70722_6765_1_298 p σ)

omit str in
private theorem ec70722_6765_1_303 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) ec70722_6765_1_23 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 ec70722_6765_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ ec70722_6765_1_2 ec70722_6765_1_23 ec70722_6765_1_34 (ec70722_6765_1_298 p σ)

omit str in
private theorem ec70722_6765_1_304 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_6765_1_23) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 ec70722_6765_1_2) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ ec70722_6765_1_2 ec70722_6765_1_23 ec70722_6765_1_34 (ec70722_6765_1_298 p σ)

omit str in
private theorem ec70722_6765_1_305 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_6765_1_10)) (Nat.mul (nat_lit 10) ec70722_6765_1_92) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_223 p σ ec70722_6765_1_10 ec70722_6765_1_92 (nat_lit 10) (ec70722_6765_1_296 p σ)

omit str in
private theorem ec70722_6765_1_306 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_6765_1_10) (Nat.mul (nat_lit 256) ec70722_6765_1_93) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_220 p σ ec70722_6765_1_10 ec70722_6765_1_93 (nat_lit 256) (ec70722_6765_1_297 p σ)

omit str in
private theorem ec70722_6765_1_307 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_6765_1_10) ec70722_6765_1_94 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_6765_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_6765_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_101 ec70722_6765_1_94) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_226 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_6765_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_6765_1_10) ec70722_6765_1_101 ec70722_6765_1_94 (ec70722_6765_1_299 p σ)

omit str in
private theorem ec70722_6765_1_308 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_167 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_174 ec70722_6765_1_167) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_174 ec70722_6765_1_167 Bool.false Bool.false (ec70722_6765_1_295 p σ)

omit str in
private theorem ec70722_6765_1_309 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec70722_6765_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec70722_6765_1_84 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_216 p σ (nat_lit 1) ec70722_6765_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116662960)) (ec70722_6765_1_302 p σ)

omit str in
private theorem ec70722_6765_1_310 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ)) ec70722_6765_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec70722_6765_1_84 (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_217 p σ (nat_lit 1) ec70722_6765_1_12 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 116662960)) (ec70722_6765_1_302 p σ)

omit str in
private theorem ec70722_6765_1_311 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) ec70722_6765_1_62 ec70722_6765_1_96 → @Eq Real ec70722_6765_1_62 ec70722_6765_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_89 ec70722_6765_1_96) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ ec70722_6765_1_23 ec70722_6765_1_62 ec70722_6765_1_89 ec70722_6765_1_96 (ec70722_6765_1_304 p σ)

omit str in
private theorem ec70722_6765_1_312 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) ec70722_6765_1_12 ec70722_6765_1_87 → @Eq Real ec70722_6765_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_6765_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_97 ec70722_6765_1_87) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_6765_1_10) ec70722_6765_1_12 ec70722_6765_1_97 ec70722_6765_1_87 (ec70722_6765_1_305 p σ)

omit str in
private theorem ec70722_6765_1_313 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_162 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_175 ec70722_6765_1_162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_175 ec70722_6765_1_162 Bool.false Bool.false (ec70722_6765_1_301 p σ)

omit str in
private theorem ec70722_6765_1_314 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_134 ec70722_6765_1_117) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_294 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_6765_1_79 p) σ hσ (ec70722_6765_1_234 p))

omit str in
private theorem ec70722_6765_1_315 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add (nat_lit 0) ec70722_6765_1_90) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_227 p σ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec70722_6765_1_23 (nat_lit 0) ec70722_6765_1_90 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM_q842 (ec70722_6765_1_215 p σ)) (ec70722_6765_1_303 p σ)

omit str in
private theorem ec70722_6765_1_316 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add (nat_lit 0) ec70722_6765_1_90) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_315 p σ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule_q842

omit str in
private theorem ec70722_6765_1_317 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real ec70722_6765_1_9 ec70722_6765_1_62 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_95 ec70722_6765_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_300 p σ (ec70722_6765_1_217 p σ ec70722_6765_1_82 ec70722_6765_1_9 (ec70722_6765_1_209 p σ) (ec70722_6765_1_214 p σ))

omit str in
private theorem ec70722_6765_1_318 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_95 ec70722_6765_1_139) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_317 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2_q842 Bool.true)

omit str in
private theorem ec70722_6765_1_319 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_169) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_169 Bool.false (nat_lit 127) (ec70722_6765_1_314 p σ hσ)

omit str in
private theorem ec70722_6765_1_320 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 10569749)) ec70722_6765_1_91) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_91 Bool.true (nat_lit 10569749) (ec70722_6765_1_316 p σ)

omit str in
private theorem ec70722_6765_1_321 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 3183359)) ec70722_6765_1_164) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_164 Bool.false (nat_lit 3183359) (ec70722_6765_1_318 p σ)

omit str in
private theorem ec70722_6765_1_322 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_69 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_32 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_124 ec70722_6765_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_251 p σ (ec70722_6765_1_244 p σ)

omit str in
private theorem ec70722_6765_1_323 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_124 ec70722_6765_1_129) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_322 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit_q842 Bool.true (ec70722_6765_1_16 p) ec70722_6765_1_21 ((by decide +kernel))).2.2.1

omit str in
private theorem ec70722_6765_1_324 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_171 ec70722_6765_1_185) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_171 ec70722_6765_1_185 Bool.false Bool.false (ec70722_6765_1_319 p σ hσ)

omit str in
private theorem ec70722_6765_1_325 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_186 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_166 ec70722_6765_1_186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_166 ec70722_6765_1_186 Bool.false Bool.false (ec70722_6765_1_321 p σ)

omit str in
private theorem ec70722_6765_1_326 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_168) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_168 Bool.false (nat_lit 127) (ec70722_6765_1_323 p σ)

omit str in
private theorem ec70722_6765_1_327 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 510) (ec70722_6765_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_131 ec70722_6765_1_113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_221 p σ (ec70722_6765_1_64 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 510) (ec70722_6765_1_13 p)) ec70722_6765_1_131 ec70722_6765_1_113 (ec70722_6765_1_216 p σ ec70722_6765_1_73 (ec70722_6765_1_64 p) (ec70722_6765_1_202 p σ) (ec70722_6765_1_239 p σ)) (ec70722_6765_1_271 p σ)

omit str in
private theorem ec70722_6765_1_328 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_131 ec70722_6765_1_113) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_327 p σ (ec70722_6765_1_44 p).2.1

omit str in
private theorem ec70722_6765_1_329 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_6765_1_24 ec70722_6765_1_12)) (Nat.add ec70722_6765_1_140 ec70722_6765_1_88) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_219 p σ ec70722_6765_1_24 ec70722_6765_1_12 ec70722_6765_1_140 ec70722_6765_1_88 (ec70722_6765_1_223 p σ ec70722_6765_1_9 ec70722_6765_1_138 (nat_lit 10) (ec70722_6765_1_216 p σ ec70722_6765_1_82 ec70722_6765_1_9 (ec70722_6765_1_209 p σ) (ec70722_6765_1_214 p σ))) (ec70722_6765_1_309 p σ)

omit str in
private theorem ec70722_6765_1_330 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_195 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_170 ec70722_6765_1_195) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_170 ec70722_6765_1_195 Bool.false Bool.false (ec70722_6765_1_326 p σ)

omit str in
private theorem ec70722_6765_1_331 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_165) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_165 Bool.false (nat_lit 127) (ec70722_6765_1_328 p σ)

omit str in
private theorem ec70722_6765_1_332 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) ec70722_6765_1_8 ec70722_6765_1_136 → @Eq Real ec70722_6765_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_6765_1_24 ec70722_6765_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_161 ec70722_6765_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_6765_1_24 ec70722_6765_1_12) ec70722_6765_1_8 ec70722_6765_1_161 ec70722_6765_1_136 (ec70722_6765_1_329 p σ)

omit str in
private theorem ec70722_6765_1_333 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (ec70722_6765_1_32 p) (ec70722_6765_1_13 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_126 ec70722_6765_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_245 p σ (ec70722_6765_1_266 p σ)

omit str in
private theorem ec70722_6765_1_334 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LT.lt Real Real.instLT (ec70722_6765_1_49 p σ) (ec70722_6765_1_69 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_111 ec70722_6765_1_123) Bool.true :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_265 p σ (ec70722_6765_1_248 p σ)

omit str in
private theorem ec70722_6765_1_335 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p))) (Nat.add ec70722_6765_1_115 ec70722_6765_1_120) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_260 p σ (ec70722_6765_1_255 p σ)

omit str in
private theorem ec70722_6765_1_336 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec70722_6765_1_215 p σ) (ec70722_6765_1_49 p σ) ec70722_6765_1_110 → @Eq Real (ec70722_6765_1_49 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_159 ec70722_6765_1_110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_222 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p)) (ec70722_6765_1_49 p σ) ec70722_6765_1_159 ec70722_6765_1_110 (ec70722_6765_1_335 p σ)

omit str in
private theorem ec70722_6765_1_337 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_126 ec70722_6765_1_109) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_333 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_6765_1_16 p) (OAI.NumberTheory.ABC.Effective.Params.X p) (ec70722_6765_1_52 p) (ec70722_6765_1_231 p))

omit str in
private theorem ec70722_6765_1_338 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 318719)) ec70722_6765_1_158) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_158 Bool.false (nat_lit 318719) (ec70722_6765_1_337 p σ)

omit str in
private theorem ec70722_6765_1_339 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real ec70722_6765_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec70722_6765_1_24 ec70722_6765_1_12) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_161 ec70722_6765_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_332 p σ (ec70722_6765_1_217 p σ ec70722_6765_1_78 ec70722_6765_1_8 (ec70722_6765_1_208 p σ) (ec70722_6765_1_235 p σ))

omit str in
private theorem ec70722_6765_1_340 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_161 ec70722_6765_1_136) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_339 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct_q842 Bool.true (nat_lit 10000000000) (nat_lit 10) (nat_lit 2) (nat_lit 9765625) ((by decide +kernel)) ((by decide +kernel)))

omit str in
private theorem ec70722_6765_1_341 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 318335)) ec70722_6765_1_187) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_187 Bool.false (nat_lit 318335) (ec70722_6765_1_340 p σ)

omit str in
private theorem ec70722_6765_1_342 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (ec70722_6765_1_60 p) (ec70722_6765_1_31 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_99 ec70722_6765_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_292 p σ (ec70722_6765_1_253 p σ)

omit str in
private theorem ec70722_6765_1_343 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_99 ec70722_6765_1_121) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_342 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe_q842 Bool.true (ec70722_6765_1_57 p) (ec70722_6765_1_20 p) (OAI.NumberTheory.ABC.Effective.Params.q_lo p) (ec70722_6765_1_233 p))

omit str in
private theorem ec70722_6765_1_344 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_61 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec70722_6765_1_13 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_112 ec70722_6765_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_276 p σ (ec70722_6765_1_272 p σ)

omit str in
private theorem ec70722_6765_1_345 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_112 ec70722_6765_1_107) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_344 p σ (ec70722_6765_1_45 p).2.1

omit str in
private theorem ec70722_6765_1_346 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_154) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_154 Bool.false (nat_lit 127) (ec70722_6765_1_343 p σ)

omit str in
private theorem ec70722_6765_1_347 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 383)) ec70722_6765_1_155) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_155 Bool.false (nat_lit 383) (ec70722_6765_1_345 p σ)

omit str in
private theorem ec70722_6765_1_348 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_14 p) (ec70722_6765_1_61 p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_106 ec70722_6765_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_280 p σ (ec70722_6765_1_279 p σ)

omit str in
private theorem ec70722_6765_1_349 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_106 ec70722_6765_1_103) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_348 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq_q842 Bool.true (OAI.NumberTheory.ABC.Effective.Params.H p) (ec70722_6765_1_56 p) (OAI.NumberTheory.ABC.Effective.Params.H_eq p))

omit str in
private theorem ec70722_6765_1_350 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 383)) ec70722_6765_1_150) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_150 Bool.false (nat_lit 383) (ec70722_6765_1_349 p σ)

omit str in
private theorem ec70722_6765_1_351 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_177 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_156 ec70722_6765_1_177) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_156 ec70722_6765_1_177 Bool.false Bool.false (ec70722_6765_1_347 p σ)

omit str in
private theorem ec70722_6765_1_352 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_198 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_157 ec70722_6765_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_157 ec70722_6765_1_198 Bool.false Bool.false (ec70722_6765_1_346 p σ)

omit str in
private theorem ec70722_6765_1_353 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_190 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_152 ec70722_6765_1_190) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_152 ec70722_6765_1_190 Bool.false Bool.false (ec70722_6765_1_350 p σ)

omit str in
private theorem ec70722_6765_1_354 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_60 p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec70722_6765_1_14 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_105 ec70722_6765_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_291 p σ (ec70722_6765_1_283 p σ)

omit str in
private theorem ec70722_6765_1_355 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_105 ec70722_6765_1_100) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_354 p σ (ec70722_6765_1_43 p).2.1

omit str in
private theorem ec70722_6765_1_356 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_149) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_149 Bool.false (nat_lit 127) (ec70722_6765_1_355 p σ)

omit str in
private theorem ec70722_6765_1_357 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real ec70722_6765_1_62 ec70722_6765_1_23 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_89 ec70722_6765_1_96) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_311 p σ (ec70722_6765_1_288 p σ)

omit str in
private theorem ec70722_6765_1_358 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_89 ec70722_6765_1_96) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_357 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear_q842 ec70722_6765_1_62 ec70722_6765_1_23 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo_q842)

omit str in
private theorem ec70722_6765_1_359 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec70722_6765_1_62) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec70722_6765_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_101 ec70722_6765_1_94) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_307 p σ (ec70722_6765_1_306 p σ)

omit str in
private theorem ec70722_6765_1_360 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_101 ec70722_6765_1_94) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_359 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose_q842 Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) ((by decide +kernel)) ((by decide +kernel))).1

omit str in
private theorem ec70722_6765_1_361 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 10569749)) ec70722_6765_1_142) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_142 Bool.false (nat_lit 10569749) (ec70722_6765_1_358 p σ)

omit str in
private theorem ec70722_6765_1_362 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real (ec70722_6765_1_49 p σ) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec70722_6765_1_1 σ) (ec70722_6765_1_31 p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_159 ec70722_6765_1_110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_336 p σ (ec70722_6765_1_261 p σ)

omit str in
private theorem ec70722_6765_1_363 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 12434)) ec70722_6765_1_147) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_147 Bool.false (nat_lit 12434) (ec70722_6765_1_360 p σ)

omit str in
private theorem ec70722_6765_1_364 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_145 ec70722_6765_1_151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_145 ec70722_6765_1_151 Bool.false Bool.false (ec70722_6765_1_361 p σ)

omit str in
private theorem ec70722_6765_1_365 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @Eq Real ec70722_6765_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec70722_6765_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_97 ec70722_6765_1_87) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_312 p σ (ec70722_6765_1_310 p σ)

omit str in
private theorem ec70722_6765_1_366 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_97 ec70722_6765_1_87) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_365 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower_q842 Bool.true (nat_lit 9765625) (nat_lit 10) (nat_lit 5) ((by decide +kernel)))

omit str in
private theorem ec70722_6765_1_367 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 318335)) ec70722_6765_1_141) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_141 Bool.false (nat_lit 318335) (ec70722_6765_1_366 p σ)

omit str in
private theorem ec70722_6765_1_368 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_148 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_143 ec70722_6765_1_148) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_143 ec70722_6765_1_148 Bool.false Bool.false (ec70722_6765_1_367 p σ)

omit str in
private theorem ec70722_6765_1_369 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_180 ec70722_6765_1_188) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_259 p σ (ec70722_6765_1_341 p σ)

omit str in
private theorem ec70722_6765_1_370 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_159 ec70722_6765_1_110) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_362 p σ ((ec70722_6765_1_33 p σ).2.2.2.2.2.2.2.2.2.2.1 (ec70722_6765_1_237 p σ hσ))

omit str in
private theorem ec70722_6765_1_371 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_201 ec70722_6765_1_199) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_201 ec70722_6765_1_199 Bool.false Bool.false (ec70722_6765_1_369 p σ)

omit str in
private theorem ec70722_6765_1_372 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_174 ec70722_6765_1_167) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_308 p σ (ec70722_6765_1_331 p σ)

omit str in
private theorem ec70722_6765_1_373 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.mul (Nat.succ (nat_lit 127)) ec70722_6765_1_184) Bool.false :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_225 p σ ec70722_6765_1_184 Bool.false (nat_lit 127) (ec70722_6765_1_370 p σ hσ)

omit str in
private theorem ec70722_6765_1_374 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_175 ec70722_6765_1_162) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_313 p σ (ec70722_6765_1_338 p σ)

omit str in
private theorem ec70722_6765_1_375 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_156 ec70722_6765_1_177) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_351 p σ (ec70722_6765_1_275 p σ)

omit str in
private theorem ec70722_6765_1_376 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_204 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_194 ec70722_6765_1_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_194 ec70722_6765_1_204 Bool.false Bool.false (ec70722_6765_1_374 p σ)

omit str in
private theorem ec70722_6765_1_377 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_203 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_193 ec70722_6765_1_203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_193 ec70722_6765_1_203 Bool.false Bool.false (ec70722_6765_1_375 p σ)

omit str in
private theorem ec70722_6765_1_378 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_171 ec70722_6765_1_185) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_324 p σ hσ (ec70722_6765_1_373 p σ hσ)

omit str in
private theorem ec70722_6765_1_379 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_170 ec70722_6765_1_195) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_330 p σ (ec70722_6765_1_372 p σ)

omit str in
private theorem ec70722_6765_1_380 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_145 ec70722_6765_1_151) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_364 p σ (ec70722_6765_1_356 p σ)

omit str in
private theorem ec70722_6765_1_381 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_143 ec70722_6765_1_148) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_368 p σ (ec70722_6765_1_363 p σ)

omit str in
private theorem ec70722_6765_1_382 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_157 ec70722_6765_1_198) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_352 p σ (ec70722_6765_1_378 p σ hσ)

omit str in
private theorem ec70722_6765_1_383 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_166 ec70722_6765_1_186) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_325 p σ (ec70722_6765_1_381 p σ)

omit str in
private theorem ec70722_6765_1_384 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_152 ec70722_6765_1_190) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_353 p σ (ec70722_6765_1_380 p σ)

omit str in
private theorem ec70722_6765_1_385 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_193 ec70722_6765_1_203) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_377 p σ (ec70722_6765_1_379 p σ)

omit str in
private theorem ec70722_6765_1_386 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_201 ec70722_6765_1_199) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_371 p σ (ec70722_6765_1_383 p σ)

omit str in
private theorem ec70722_6765_1_387 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_194 ec70722_6765_1_204) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_376 p σ (ec70722_6765_1_382 p σ hσ)

omit str in
private theorem ec70722_6765_1_388 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) ec70722_6765_1_213 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_212 ec70722_6765_1_213) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ ec70722_6765_1_212 ec70722_6765_1_213 Bool.false Bool.false (ec70722_6765_1_386 p σ)

omit str in
private theorem ec70722_6765_1_389 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add ec70722_6765_1_212 ec70722_6765_1_213) (Bool.or Bool.false Bool.false) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) ↦ ec70722_6765_1_388 p σ (ec70722_6765_1_387 p σ hσ)

omit str in
private theorem ec70722_6765_1_391 :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec70722_6765_1_215 p σ) (Nat.add k l) (Bool.or s t) :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) ↦ ec70722_6765_1_224 p σ

omit str in
private theorem ec70722_6765_1_392_q842_oai :
    ∀ (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ → Not (@LE.le Real Real.instLE (ec70722_6765_1_66 p) (ec70722_6765_1_46 p σ)) → False :=
  fun (p : OAI.NumberTheory.ABC.Effective.Params) (σ : Real) (hσ : @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (OAI.NumberTheory.ABC.Effective.Params.X p) (@OfNat.ofNat Nat (nat_lit 510) (instOfNatNat (nat_lit 510))))) σ) (h : Not (@LE.le Real Real.instLE (ec70722_6765_1_66 p) (ec70722_6765_1_46 p σ))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish_q842 (nat_lit 116662960) ec70722_6765_1_84 (ec70722_6765_1_211 p σ) (Nat.add ec70722_6765_1_228 ec70722_6765_1_229) (ec70722_6765_1_391 p σ ec70722_6765_1_228 ec70722_6765_1_229 Bool.true Bool.false (ec70722_6765_1_391 p σ ec70722_6765_1_206 ec70722_6765_1_210 Bool.true Bool.false (ec70722_6765_1_391 p σ ec70722_6765_1_183 ec70722_6765_1_197 Bool.true Bool.false (ec70722_6765_1_391 p σ ec70722_6765_1_163 ec70722_6765_1_98 Bool.true Bool.true (ec70722_6765_1_225 p σ ec70722_6765_1_160 Bool.true (nat_lit 127) (ec70722_6765_1_334 p σ (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt_q842 Bool.true (ec70722_6765_1_390 p σ) (ec70722_6765_1_66 p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe_q842 (ec70722_6765_1_66 p) (ec70722_6765_1_390 p σ) h) (ec70722_6765_1_237 p σ hσ)))) (ec70722_6765_1_320 p σ)) (ec70722_6765_1_384 p σ)) (ec70722_6765_1_385 p σ)) (ec70722_6765_1_389 p σ hσ)) ((by decide +kernel))

end OAI.NumberTheory.ABC.Effective.Fold.Pad
end
end

theorem solution : type_of% @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_6765_1_392_q842_oai := @OAI.NumberTheory.ABC.Effective.Fold.Pad.ec70722_6765_1_392_q842_oai
